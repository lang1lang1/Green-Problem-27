import Green27.EntropyCoding

/-! The four overlap cases for candidate positions in one matching of a path. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy
namespace Path

/- A is the finite type of admissible ordered pairs, first is their
initial vertex, and out lists the two letters of the alternative pair. -/
variable {A V L : Type*} [Fintype A] [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

def multiplicity (first : A → V) (out : A → Bool → L) (v : V) (u w : L) : ℝ :=
  ∑ e, if first e = v ∧ out e true = u ∧ out e false = w then (1 : ℝ) else 0

structure Bounds (first : A → V) (out : A → Bool → L) (Δ : ℝ) : Prop where
  preimages : ∀ u w, (univ.filter (fun e => out e true = u ∧ out e false = w)).card ≤ 4
  degree : ∀ v u b, ((univ.filter (fun e => first e = v ∧ out e b = u)).card : ℝ) ≤ Δ

variable {first : A → V} {out : A → Bool → L} {Δ : ℝ}

omit [Fintype V] [Fintype L] in
lemma mult_nonneg (first : A → V) (out : A → Bool → L) (v : V) (u w : L) :
    0 ≤ multiplicity first out v u w :=
  sum_nonneg fun _ _ => by split <;> norm_num

omit [Fintype L] in
private lemma sum_mult (b : Bounds first out Δ) (u w : L) :
    ∑ v, multiplicity first out v u w ≤ 4 := by
  unfold multiplicity
  rw [sum_comm]
  calc
    _ = ∑ e, if out e true = u ∧ out e false = w then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro e _
      simp [ite_and]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast b.preimages u w

omit [Fintype L] in
lemma mult_le (b : Bounds first out Δ) (v : V) (u w : L) :
    multiplicity first out v u w ≤ 4 :=
  (single_le_sum (f := fun v => multiplicity first out v u w)
    (fun _ _ => mult_nonneg _ _ _ _ _) (mem_univ v)).trans (sum_mult b u w)

omit [Fintype V] in
private lemma output_count (b : Bounds first out Δ) (z : Bool) (u : L) :
    ∑ e, (if out e z = u then (1 : ℝ) else 0) ≤
      4 * Fintype.card L := by
  calc
    _ = ∑ w, ∑ e, if out e z = u ∧ out e (!z) = w then (1 : ℝ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      by_cases h : out e z = u <;> simp [h]
    _ ≤ ∑ _ : L, (4 : ℝ) := by
      apply sum_le_sum
      intro w _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      cases z
      · have e : ∀ x, (out x false = u ∧ out x true = w) ↔
            (out x true = w ∧ out x false = u) := fun _ => and_comm
        simp only [Bool.not_false, e]
        exact_mod_cast b.preimages w u
      · exact_mod_cast b.preimages u w
    _ = _ := by simp [mul_comm]

omit [Fintype L] in
private lemma sum_three (b : Bounds first out Δ) (a c : Bool) :
    ∑ z : V × A, multiplicity first out z.1 (out z.2 a) (out z.2 c) ≤
      Fintype.card A * (4:ℝ) := by
  rw [Fintype.sum_prod_type, sum_comm]
  simpa using (sum_le_sum (s := univ) (fun e _ => sum_mult b (out e a) (out e c)))

private lemma sum_five (b : Bounds first out Δ) (a c : Bool) :
    ∑ z : V × A × A, multiplicity first out z.1 (out z.2.1 a) (out z.2.2 c) ≤
      Fintype.card A * (4 * (Fintype.card L:ℝ))^2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := A), multiplicity, sum_comm (α := A) (γ := V)]
  simp_rw [ite_and]
  simp only [sum_ite_eq, mem_univ, ite_true]
  calc
    _ = ∑ e : A, (∑ x, if out x a = out e true then (1:ℝ) else 0) *
         ∑ y, if out y c = out e false then (1:ℝ) else 0 := by
      simp_rw [sum_mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro x _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro e _
      by_cases h : out x a = out e true <;> simp [h, eq_comm]
    _ ≤ ∑ _ : A, (4 * (Fintype.card L:ℝ))^2 := by
      apply sum_le_sum
      intro e _
      rw [sq]
      exact mul_le_mul (output_count b _ _) (output_count b _ _)
        (sum_nonneg (fun _ _ => by split <;> norm_num)) (by positivity)
    _ = _ := by simp

omit [Fintype V] in
private lemma sum_four_left (b : Bounds first out Δ) (a c : Bool) :
    ∑ z : A × A, multiplicity first out (first z.1) (out z.1 a) (out z.2 c) ≤
      Fintype.card A * (Δ * (4 * (Fintype.card L:ℝ))) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : A, Δ * (4 * (Fintype.card L:ℝ)) := by
      apply sum_le_sum
      intro x _
      unfold multiplicity
      rw [sum_comm]
      calc
        _ ≤ ∑ e, if first e = first x ∧ out e true = out x a then
            (4 * (Fintype.card L:ℝ)) else 0 := by
          apply sum_le_sum
          intro e _
          by_cases h : first e = first x ∧ out e true = out x a
          · simpa [h.1,h.2,eq_comm] using output_count b c (out e false)
          · simp [← and_assoc, h]
        _ ≤ _ := by
          rw [← sum_filter,sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (b.degree _ _ _) (by positivity)
    _ = _ := by simp

omit [Fintype V] in
private lemma sum_four_right (b : Bounds first out Δ) (a c : Bool) :
    ∑ z : A × A, multiplicity first out (first z.1) (out z.2 a) (out z.1 c) ≤
      Fintype.card A * (Δ * (4 * (Fintype.card L:ℝ))) := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : A, Δ * (4 * (Fintype.card L:ℝ)) := by
      apply sum_le_sum
      intro x _
      unfold multiplicity
      rw [sum_comm]
      calc
        _ ≤ ∑ e, if first e = first x ∧ out e false = out x c then
            (4 * (Fintype.card L:ℝ)) else 0 := by
          apply sum_le_sum
          intro e _
          by_cases h : first e = first x ∧ out e false = out x c
          · simpa [h.1,h.2,eq_comm] using output_count b a (out e true)
          · have he (u : A) : ¬ (first e = first x ∧ out e true = out u a ∧ out e false = out x c) :=
              fun t => h ⟨t.1,t.2.2⟩
            simp [he,h]
        _ ≤ _ := by
          rw [← sum_filter,sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (b.degree _ _ _) (by positivity)
    _ = _ := by simp

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [DecidableEq A]

/-- Joint atom bounds for the distinct path positions in three, four,
or five slots of the path. Within a color class all edges are disjoint. -/
structure SlotBounds (P : Walk.Law Ω) (first : A → V) (J : ι → Ω → A)
    (color : ι → Bool) (q : ℝ) : Prop where
  three : ∀ i j, color i = color j → i ≠ j → ∀ t,
    mass P (pair (first ∘ J i) (J j)) t ≤ q^3
  four : ∀ i j, color i = color j → i ≠ j → ∀ t,
    mass P (pair (J i) (J j)) t ≤ q^4
  five : ∀ i j k, color i = color j → color i = color k → i ≠ j → i ≠ k → j ≠ k →
    ∀ t, mass P (pair (first ∘ J i) (pair (J j) (J k))) t ≤ q^5

private lemma atom_sum {B : Type*} [Fintype B] [DecidableEq B]
    (P : Walk.Law Ω) (g : Ω → B) (u : B → ℝ) (hu : ∀ b, 0 ≤ u b)
    {t : ℝ} (hm : ∀ b, mass P g b ≤ t) :
    ∑ ω, P.p ω * u (g ω) ≤ t * ∑ b, u b := by
  rw [← sum_mass_mul P g univ (fun _ => mem_univ _) u, mul_sum]
  exact sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (hm b) (hu b))

abbrev Slot (ι : Type*) := ι × Bool

def count (first : A → V) (out : A → Bool → L) (J : ι → Ω → A)
    (color : ι → Bool) (i : ι) (a b : Slot ι) (ω : Ω) :=
  if color i = color a.1 ∧ color i = color b.1 then
    multiplicity first out (first (J i ω)) (out (J a.1 ω) a.2) (out (J b.1 ω) b.2)
  else 0

omit [Fintype ι] in
private lemma count_expectation (P : Walk.Law Ω) (J : ι → Ω → A)
    (color : ι → Bool) (i : ι) (a b : Slot ι) (h : Bounds first out Δ)
    {q : ℝ} (hp : SlotBounds P first J color q) (hq : 0 ≤ q) (hd : 0 ≤ Δ) :
    ∑ ω, P.p ω * count first out J color i a b ω ≤
      (if i = a.1 ∧ i = b.1 then (4:ℝ) else 0) +
      (if a.1 = b.1 then q^3 * (Fintype.card A * 4) else 0) +
      (if i = a.1 then q^4 * (Fintype.card A * (Δ * (4*Fintype.card L))) else 0) +
      (if i = b.1 then q^4 * (Fintype.card A * (Δ * (4*Fintype.card L))) else 0) +
      q^5 * (Fintype.card A * (4 * (Fintype.card L:ℝ))^2) := by
  obtain ⟨u,c⟩ := a
  obtain ⟨v,d⟩ := b
  dsimp [count]
  by_cases hc : color i = color u ∧ color i = color v
  case neg => simp only [ite_eq_right hc, mul_zero,sum_const_zero]; split_ifs <;> positivity
  simp only [ite_eq_left hc]
  by_cases h1 : i = u
  · subst u
    by_cases h2 : i = v
    · subst v
      apply le_trans (b := ∑ ω, P.p ω * 4)
      · exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (mult_le h _ _ _) (P.positive _).le
      · rw [← sum_mul, P.total, one_mul]
        simp only [and_self, ite_true]
        linarith [show 0 ≤ q^3 * (Fintype.card A * 4) by positivity,
          show 0 ≤ q^4 * (Fintype.card A * (Δ * (4*Fintype.card L))) by positivity,
          show 0 ≤ q^5 * (Fintype.card A * (4 * (Fintype.card L:ℝ))^2) by positivity]
    · have e := atom_sum P (pair (J i) (J v))
        (fun t => multiplicity first out (first t.1) (out t.1 c) (out t.2 d))
        (fun _ => mult_nonneg _ _ _ _ _) (hp.four i v hc.2 h2)
      apply (e.trans (mul_le_mul_of_nonneg_left (sum_four_left h c d) (by positivity))).trans
      simp only [h2, ite_true, and_false, ite_false, zero_add, add_zero]
      exact le_add_of_nonneg_right (by positivity)
  by_cases h2 : i = v
  · subst v
    have e := atom_sum P (pair (J i) (J u))
      (fun t => multiplicity first out (first t.1) (out t.2 c) (out t.1 d))
      (fun _ => mult_nonneg _ _ _ _ _) (hp.four i u hc.1 h1)
    apply (e.trans (mul_le_mul_of_nonneg_left (sum_four_right h c d) (by positivity))).trans
    simp only [h1,Ne.symm h1, ite_true, false_and, ite_false, zero_add]
    exact le_add_of_nonneg_right (by positivity)
  by_cases huv : u = v
  · subst v
    have e := atom_sum P (pair (first ∘ J i) (J u))
      (fun t => multiplicity first out t.1 (out t.2 c) (out t.2 d))
      (fun _ => mult_nonneg _ _ _ _ _) (hp.three i u hc.1 h1)
    apply (e.trans (mul_le_mul_of_nonneg_left (sum_three h c d) (by positivity))).trans
    simp only [h1, ite_true, false_and, ite_false, zero_add, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have e := atom_sum P (pair (first ∘ J i) (pair (J u) (J v)))
    (fun t => multiplicity first out t.1 (out t.2.1 c) (out t.2.2 d))
    (fun _ => mult_nonneg _ _ _ _ _) (hp.five i u v hc.1 hc.2 h1 h2 huv)
  apply (e.trans (mul_le_mul_of_nonneg_left (sum_five h c d) (by positivity))).trans
  simp [h1,h2,huv]

private theorem slot_count (i : ι) (a b c d : ℝ) :
    (∑ u : Slot ι, ∑ v : Slot ι,
      ((if i = u.1 ∧ i = v.1 then a else 0) + (if u.1 = v.1 then b else 0) +
      (if i = u.1 then c else 0) + (if i = v.1 then c else 0) + d)) =
      4*a + 4*(Fintype.card ι : ℝ)*b + 8*(Fintype.card ι : ℝ)*c +
        4*(Fintype.card ι : ℝ)^2*d := by
  simp_rw [Fintype.sum_prod_type]
  simp [sum_add_distrib, ite_and, sum_ite_irrel]
  ring

def budget (n e M : ℕ) (q Δ : ℝ) : ℝ :=
  16 + 4*n*(q^3*(e*4)) + 8*n*(q^4*(e*(Δ*(4*M)))) + 4*(n:ℝ)^2*(q^5*(e*(4*(M:ℝ))^2))

/-- The four summands account for the two true slots, two slots of
another edge, one true slot and another slot, and two other edges. -/
theorem candidate_bound (P : Walk.Law Ω) (J : ι → Ω → A)
    (color : ι → Bool) (i : ι) (h : Bounds first out Δ)
    {q : ℝ} (hp : SlotBounds P first J color q) (hq : 0 ≤ q) (hd : 0 ≤ Δ) :
    ∑ ω, P.p ω * (∑ a, ∑ b, count first out J color i a b ω) ≤
      budget (Fintype.card ι) (Fintype.card A) (Fintype.card L) q Δ := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have e := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => count_expectation P J color i a b h hp hq hd
  rw [slot_count] at e
  simp_rw [sum_comm (α := Slot ι) (γ := Ω)]
  unfold budget
  norm_num only [show (4:ℝ)*4 = 16 by norm_num] at e
  exact e

end Path

end Green27.Entropy
