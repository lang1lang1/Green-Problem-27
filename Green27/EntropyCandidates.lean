import Green27.EntropyInformation

/-! The first moment of the total weight of all possible reconstructions. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy
namespace Shuffle

variable {Ω ι β L : Type*} [DecidableEq ι] [Fintype ι] [Fintype β] [DecidableEq β]
  [DecidableEq L]

omit [Fintype β] in
private theorem rect_prob (s : Finset Ω) (p : Ω → ℝ) (f g : Ω → β)
    (U V : Finset β) {B : ℝ}
    (h : ∀ u v, ∑ ω ∈ s, (if f ω = u ∧ g ω = v then p ω else 0) ≤ B) :
    ∑ ω ∈ s, (if f ω ∈ U ∧ g ω ∈ V then p ω else 0) ≤ U.card * V.card * B := by
  calc
    _ = ∑ u ∈ U, ∑ v ∈ V, ∑ ω ∈ s, if f ω = u ∧ g ω = v then p ω else 0 := by
      simp_rw [sum_comm (s := V) (t := s)]
      rw [sum_comm (s := U)]
      apply sum_congr rfl
      intro ω _
      simp [ite_and, sum_ite_irrel]
    _ ≤ ∑ _ ∈ U, ∑ _ ∈ V, B := sum_le_sum fun u _ => sum_le_sum fun v _ => h u v
    _ = _ := by simp [mul_assoc]

def partners (E : ι → β → Prop) (i : ι) := univ.filter (E i)

def choices (E : ι → β → Prop) (T : ι → β → Bool → L) (a : Slot ι) (u : L) :=
  (partners E a.1).filter (fun j => T a.1 j a.2 = u)

def preimages (E : ι → β → Prop) (T : ι → β → Bool → L) (u v : L) : ℕ :=
  ∑ i, ((partners E i).filter (fun j => T i j true = u ∧ T i j false = v)).card

def total (E : ι → β → Prop) (T : ι → β → Bool → L) (ρ : L → ℝ) (u v : L) :=
  ∑ i, ∑ j ∈ partners E i,
    if T i j true = u ∧ T i j false = v then (ρ u * ρ v)⁻¹ else 0

omit [DecidableEq ι] [DecidableEq β] in
private lemma total_eq (E : ι → β → Prop) (T : ι → β → Bool → L) (ρ : L → ℝ) (u v : L) :
    total E T ρ u v = (preimages E T u v : ℝ) * (ρ u * ρ v)⁻¹ := by
  unfold total preimages
  rw [Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- One factor for each source position, divided by the reference mass. -/
def factor (E : ι → β → Prop) (T : ι → β → Bool → L) (ρ : L → ℝ) (a : Slot ι) (u : L) :=
  ((choices E T a u).card : ℝ) / ρ u

def cost (E : ι → β → Prop) (T : ι → β → Bool → L) (ρ : L → ℝ)
    (a b : Slot ι) :=
  ∑ i, ∑ j ∈ partners E i,
    factor E T ρ a (T i j true) * factor E T ρ b (T i j false)

omit [DecidableEq ι] in
private lemma total_cross (s : Finset Ω) (p : Ω → ℝ) (J : Ω → ι → β)
    (E : ι → β → Prop) (T : ι → β → Bool → L) (ρ : L → ℝ)
    (hr : ∀ u, 0 < ρ u)
    (hj : ∀ ω ∈ s, ∀ i, E i (J ω i))
    (a b : Slot ι) {B : ℝ}
    (hatom : ∀ u v, ∑ ω ∈ s, (if J ω a.1 = u ∧ J ω b.1 = v then p ω else 0) ≤ B) :
    ∑ ω ∈ s, p ω * total E T ρ (T a.1 (J ω a.1) a.2) (T b.1 (J ω b.1) b.2)
      ≤ B * cost E T ρ a b := by
  unfold total cost
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j hj'
  let U := choices E T a (T i j true)
  let V := choices E T b (T i j false)
  have hbound := rect_prob s p (fun ω => J ω a.1) (fun ω => J ω b.1) U V hatom
  calc
    _ = (∑ ω ∈ s, if J ω a.1 ∈ U ∧ J ω b.1 ∈ V then p ω else 0) *
          (ρ (T i j true) * ρ (T i j false))⁻¹ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro ω hw
      simp only [U,V,choices,partners,mem_filter,mem_univ,true_and,hj ω hw]
      by_cases h : T i j true = T a.1 (J ω a.1) a.2 ∧ T i j false = T b.1 (J ω b.1) b.2
      · simp [h.1,h.2]
      · simp [h, show ¬(T a.1 (J ω a.1) a.2 = T i j true ∧ T b.1 (J ω b.1) b.2 = T i j false)
          from fun h' => h ⟨h'.1.symm,h'.2.symm⟩]
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_right hbound
        (inv_nonneg.mpr (mul_nonneg (hr _).le (hr _).le)))
      unfold U V factor
      simp only [div_eq_mul_inv, mul_inv]
      exact le_of_eq (by ring)

omit [DecidableEq ι] [DecidableEq β] in
private theorem sum_cost (E : ι → β → Prop) (T : ι → β → Bool → L) (ρ : L → ℝ)
    (hr : ∀ u, 0 < ρ u) {K d : ℝ}
    (hK : ∀ u, ∑ a, ((choices E T a u).card : ℝ) ≤ K * ρ u)
    (hd : ∀ i, ((partners E i).card : ℝ) ≤ d) :
    ∑ a, ∑ b, cost E T ρ a b ≤ (Fintype.card ι : ℝ) * (d * K^2) := by
  have hfac : ∀ u, 0 ≤ ∑ a, factor E T ρ a u := fun u =>
    sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (hr u).le
  have hfac' : ∀ u, ∑ a, factor E T ρ a u ≤ K := by
    intro u
    unfold factor
    simp_rw [div_eq_mul_inv, ← sum_mul, ← div_eq_mul_inv]
    exact (div_le_iff₀ (hr u)).mpr (hK u)
  unfold cost
  simp_rw [sum_comm (α := ι) (γ := Slot ι)]
  calc
    _ ≤ ∑ _ : ι, d*K^2 := by
      apply sum_le_sum
      intro i _
      simp_rw [sum_comm (α := β) (γ := Slot ι)]
      calc
        _ ≤ ∑ _ ∈ partners E i, K^2 := by
          apply sum_le_sum
          intro j _
          rw [← sum_mul_sum, sq]
          exact mul_le_mul (hfac' _) (hfac' _) (hfac _) ((hfac (T i j true)).trans (hfac' _))
        _ ≤ d*K^2 := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]

variable {α : Type*}

omit [DecidableEq β] in
private lemma unshuffle (E : α → ι → β → Prop) (T : α → ι → β → Bool → L)
    (ρ : α → L → ℝ) (hr : ∀ x u, 0 < ρ x u) (x : α) (J : ι → β)
    (π : Equiv.Perm (Slot ι)) (Y : Slot ι → L)
    (hy : ∀ i b, Y (π (i,b)) = T x i (J i) b) :
    ∑ i, ∑ c, weight E T ρ (x,Y) i c ≤ ∑ a : Slot ι, ∑ b : Slot ι, total (E x) (T x) (ρ x)
        (T x a.1 (J a.1) a.2) (T x b.1 (J b.1) b.2) := by
  calc
    _ ≤ ∑ i, ∑ j ∈ partners (E x) i, ∑ a, ∑ b,
      if T x i j true = Y a ∧ T x i j false = Y b then (ρ x (Y a) * ρ x (Y b))⁻¹ else 0 := by
        apply sum_le_sum
        intro i _
        unfold partners
        rw [Fintype.sum_prod_type, sum_filter]
        apply sum_le_sum
        intro j _
        rw [Fintype.sum_prod_type]
        by_cases hej : E x i j
        · rw [ite_eq_left hej]
          apply sum_le_sum
          intro a _
          apply sum_le_sum
          intro b _
          dsimp [weight]
          split
          · next h => rw [ite_eq_left ⟨h.2.2.1.symm,h.2.2.2.symm⟩]
          · split
            · exact inv_nonneg.mpr (mul_nonneg (hr _ _).le (hr _ _).le)
            · exact le_rfl
        · simp [weight,hej]
    _ = ∑ a, ∑ b, total (E x) (T x) (ρ x) (Y a) (Y b) := by
        unfold total
        simp_rw [sum_comm (α := Slot ι) (γ := β)]
        simp_rw [sum_comm (α := Slot ι) (γ := ι)]
    _ = _ := by
        rw [← Equiv.sum_comp π (fun a => ∑ b, total (E x) (T x) (ρ x) (Y a) (Y b))]
        apply sum_congr rfl
        rintro ⟨i,z⟩ _
        rw [← Equiv.sum_comp π (fun b => total (E x) (T x) (ρ x) (Y (π (i,z))) (Y b))]
        apply sum_congr rfl
        rintro ⟨j,z'⟩ _
        rw [hy,hy]

omit [DecidableEq ι] [DecidableEq β] in
private lemma total_same (E : ι → β → Prop) (T : ι → β → Bool → L)
    (ρ : L → ℝ) (hr : ∀ u, 0 < ρ u) (u v : L) {A : ℝ}
    (hA : ∀ u, (ρ u)⁻¹ ≤ A)
    (hpre : ∀ u v, preimages E T u v ≤ 4) :
    total E T ρ u v ≤ 4*A^2 := by
  rw [total_eq, mul_inv, sq]
  have hAp : 0 ≤ A := (inv_pos.mpr (hr u)).le.trans (hA u)
  exact mul_le_mul (by exact_mod_cast hpre u v)
    (mul_le_mul (hA u) (hA v) (inv_pos.mpr (hr v)).le hAp)
    (mul_nonneg (inv_pos.mpr (hr u)).le (inv_pos.mpr (hr v)).le) (by norm_num)

private lemma same_count (C : ℝ) :
    (∑ a : Slot ι, ∑ b : Slot ι, if a.1 = b.1 then C else 0) =
      (Fintype.card ι : ℝ) * (4*C) := by
  simp_rw [Fintype.sum_prod_type]
  simp [sum_add_distrib]
  ring

private lemma fiber_bound (s : Finset Ω) (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (J : Ω → ι → β) (E : ι → β → Prop) (T : ι → β → Bool → L)
    (ρ : L → ℝ) (hr : ∀ u, 0 < ρ u)
    (hj : ∀ ω ∈ s, ∀ i, E i (J ω i))
    {A K d t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ u, (ρ u)⁻¹ ≤ A)
    (hpre : ∀ u v, preimages E T u v ≤ 4)
    (hK : ∀ u, ∑ a, ((choices E T a u).card : ℝ) ≤ K * ρ u)
    (hd : ∀ i, ((partners E i).card : ℝ) ≤ d)
    (hatom : ∀ i j, i ≠ j → ∀ u v,
      ∑ ω ∈ s, (if J ω i = u ∧ J ω j = v then p ω else 0) ≤
        (∑ ω ∈ s, p ω)*t) :
    ∑ ω ∈ s, p ω * (∑ a : Slot ι, ∑ b : Slot ι, total E T ρ
        (T a.1 (J ω a.1) a.2) (T b.1 (J ω b.1) b.2)) ≤
      (∑ ω ∈ s, p ω) * ((Fintype.card ι : ℝ) * (16*A^2+t*d*K^2)) := by
  let m := ∑ ω ∈ s, p ω
  have hm : 0 ≤ m := sum_nonneg (fun _ _ => hp _)
  have hnonneg : ∀ a b, 0 ≤ cost E T ρ a b := by
    intro a b
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (hr _).le)
      (div_nonneg (Nat.cast_nonneg _) (hr _).le)
  simp_rw [mul_sum (s := univ)]
  rw [sum_comm]
  calc
    _ ≤ ∑ a : Slot ι, ∑ b : Slot ι,
        ((if a.1 = b.1 then m*(4*A^2) else 0) + m*t*cost E T ρ a b) := by
      apply sum_le_sum
      intro a _
      rw [sum_comm]
      apply sum_le_sum
      intro b _
      by_cases he : a.1 = b.1
      · rw [ite_eq_left he]
        apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hm ht) (hnonneg a b)))
        unfold m
        rw [sum_mul]
        exact sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
          (total_same E T ρ hr _ _ hA hpre) (hp ω))
      · rw [ite_eq_right he,zero_add]
        exact total_cross s p J E T ρ hr hj a b (hatom _ _ he)
    _ ≤ _ := by
      simp_rw [sum_add_distrib, ← mul_sum]
      rw [same_count]
      have h := mul_le_mul_of_nonneg_left (sum_cost E T ρ hr hK hd) (mul_nonneg hm ht)
      change _ ≤ m * _
      linarith only [h]

variable [Fintype Ω] [DecidableEq α]

/-- For the original parameterization, take A = 2M, K = 4sd and
t = 1/(cd)^2. The shared row contributes 16A² per input and the two
separate rows contribute at most tdK² per input. -/
theorem mean_candidate_weight (P : Walk.Law Ω) (X : Ω → α)
    (J : Ω → ι → β) (π : Ω → Equiv.Perm (Slot ι)) (Y : Ω → Slot ι → L)
    (E : α → ι → β → Prop) (T : α → ι → β → Bool → L)
    (ρ : α → L → ℝ) (hr : ∀ x u, 0 < ρ x u)
    (hj : ∀ ω i, E (X ω) i (J ω i))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = T (X ω) i (J ω i) b)
    {A K d t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ x u, (ρ x u)⁻¹ ≤ A)
    (hpre : ∀ x ∈ outcomes X, ∀ u v, preimages (E x) (T x) u v ≤ 4)
    (hK : ∀ x ∈ outcomes X, ∀ u, ∑ a, ((choices (E x) (T x) a u).card : ℝ) ≤ K * ρ x u)
    (hd : ∀ x ∈ outcomes X, ∀ i, ((partners (E x) i).card : ℝ) ≤ d)
    (hatom : ∀ x ∈ outcomes X, ∀ i j, i ≠ j → ∀ u v,
      ∑ ω with X ω = x, (if J ω i = u ∧ J ω j = v then P.p ω else 0) ≤ mass P X x * t) :
    ∑ ω, P.p ω * (∑ i, ∑ c, weight E T ρ (X ω,Y ω) i c) ≤
      (Fintype.card ι : ℝ) * (16*A^2+t*d*K^2) := by
  let g (ω : Ω) := P.p ω * (∑ i, ∑ c, weight E T ρ (X ω,Y ω) i c)
  calc
    _ = ∑ x ∈ outcomes X, ∑ ω with X ω = x, g ω := by
      simp_rw [sum_filter]
      rw [sum_comm]
      exact sum_congr rfl (fun ω _ => (sum_ite_eq_of_mem _ (X ω) (fun _ => g ω) (realized X ω)).symm)
    _ ≤ ∑ x ∈ outcomes X, mass P X x * ((Fintype.card ι : ℝ) * (16*A^2+t*d*K^2)) := by
      apply sum_le_sum
      intro x hx
      have hJ : ∀ ω ∈ (univ.filter (fun ω => X ω = x)), ∀ i, E x i (J ω i) := by
        intro ω hω i
        rw [← (mem_filter.mp hω).2]
        exact hj ω i
      apply le_trans _ (fiber_bound _ P.p (fun ω => (P.positive ω).le) J (E x) (T x)
        (ρ x) (hr x) hJ ht (hA x) (hpre x hx) (hK x hx) (hd x hx) (hatom x hx))
      apply sum_le_sum
      intro ω hω
      unfold g
      rw [← (mem_filter.mp hω).2]
      exact mul_le_mul_of_nonneg_left (unshuffle E T ρ hr _ (J ω) (π ω) (Y ω) (hy ω))
        (P.positive ω).le
    _ = _ := by rw [← sum_mul, sum_mass, one_mul]

end Shuffle

end Green27.Entropy
