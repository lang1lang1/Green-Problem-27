import Green27.Walk
import Mathlib.Tactic.Positivity

/-! Finite entropy estimates for the two output lists of the path. -/

noncomputable section
open Finset
namespace Green27.Entropy

variable {Ω α β γ δ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq δ]

def outcomes (X : Ω → α) : Finset α := univ.image X

lemma realized (X : Ω → α) (ω : Ω) : X ω ∈ outcomes X :=
  mem_image_of_mem _ (mem_univ ω)

def mass (P : Walk.Law Ω) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω with X ω = a, P.p ω

def H (P : Walk.Law Ω) (X : Ω → α) : ℝ :=
  -∑ ω, P.p ω * Real.log (mass P X (X ω))

def pair (X : Ω → α) (Y : Ω → β) (ω : Ω) := (X ω, Y ω)

def info (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) :=
  H P X + H P Y - H P (pair X Y)

def cond (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) :=
  H P (pair Y X) - H P Y

def condInfo (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :=
  cond P X Z - cond P X (pair Z Y)

lemma mass_nonneg (P : Walk.Law Ω) (X : Ω → α) (a : α) : 0 ≤ mass P X a :=
  sum_nonneg (fun i _ => (P.positive i).le)

lemma mass_pos (P : Walk.Law Ω) (X : Ω → α) (ω : Ω) : 0 < mass P X (X ω) :=
  (P.positive ω).trans_le (single_le_sum (f := P.p) (fun i _ => (P.positive i).le)
    (mem_filter.mpr ⟨mem_univ _, rfl⟩))

lemma sum_mass_mul (P : Walk.Law Ω) (X : Ω → α) (S : Finset α) (hs : ∀ ω, X ω ∈ S)
    (f : α → ℝ) :
    ∑ x ∈ S, mass P X x * f x = ∑ ω, P.p ω * f (X ω) := by
  unfold mass
  simp_rw [sum_mul, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  exact sum_ite_eq_of_mem S (X ω) (fun x => P.p ω * f x) (hs ω)

lemma sum_mass (P : Walk.Law Ω) (X : Ω → α) :
    ∑ x ∈ outcomes X, mass P X x = 1 := by
  simpa [P.total] using sum_mass_mul P X (outcomes X) (realized X) (fun _ => 1)

lemma marginal (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b ∈ outcomes Y, mass P (pair X Y) (a,b) = mass P X a := by
  unfold mass
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases h : X ω = a
  · simp [pair, h, realized Y ω]
  · simp [pair, h]

/-- Every realized outcome has positive reference probability. Values
outside the support can have zero reference probability. -/
theorem reference (P : Walk.Law Ω) (X : Ω → α) (q : α → ℝ)
    (hp : ∀ ω, 0 < q (X ω)) (hq : ∑ x ∈ outcomes X, q x ≤ 1) :
    H P X ≤ -∑ ω, P.p ω * Real.log (q (X ω)) := by
  have point : ∀ x ∈ outcomes X,
      mass P X x * Real.log (q x) - mass P X x * Real.log (mass P X x) ≤
        q x - mass P X x := by
    intro x hx
    obtain ⟨ω, -, rfl⟩ := mem_image.mp hx
    have hm := mass_pos P X ω
    have h := Real.log_le_sub_one_of_pos (div_pos (hp ω) hm)
    rw [Real.log_div (hp ω).ne' hm.ne'] at h
    have e := mul_le_mul_of_nonneg_left h hm.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hm.ne', mul_one] at e
    exact e
  have e := sum_le_sum point
  rw [sum_sub_distrib, sum_sub_distrib, sum_mass, sum_mass_mul P X _ (realized X)
    (fun x => Real.log (q x)), sum_mass_mul P X _ (realized X)
    (fun x => Real.log (mass P X x))] at e
  unfold H
  linarith

lemma outcome_card_pos (P : Walk.Law Ω) (X : Ω → α) :
    0 < (outcomes X).card := by
  by_contra! he
  have h := sum_mass P X
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero he), sum_empty] at h
  exact zero_ne_one h

theorem entropy_le_log_card (P : Walk.Law Ω) (X : Ω → α) :
    H P X ≤ Real.log (outcomes X).card := by
  have h : 0 < ((outcomes X).card : ℝ) := by exact_mod_cast outcome_card_pos P X
  have hm : ∑ _x ∈ outcomes X, ((outcomes X).card : ℝ)⁻¹ ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ h.ne']
  apply le_trans (reference P X _ (fun _ => inv_pos.mpr h) hm)
  rw [← sum_mul, P.total, one_mul, Real.log_inv, neg_neg]

theorem entropy_mono (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ i j, Y i = Y j → X i = X j) : H P X ≤ H P Y := by
  unfold H
  apply neg_le_neg
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (P.positive ω).le
  apply Real.log_le_log (mass_pos P Y ω)
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.mpr ⟨mem_univ _, h i ω (mem_filter.mp hi).2⟩)
    (fun i _ _ => (P.positive i).le)

/-- Compare the joint law against a law that resamples X and Y
independently within each fiber of Z. -/
theorem common_information (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    H P (pair X Y) ≤ H P (pair Z X) + H P (pair Z Y) - H P Z := by
  let r (z : γ) (x : α) (y : β) :=
    mass P (pair Z X) (z,x) * mass P (pair Z Y) (z,y) / mass P Z z
  let q (p : α × β) := ∑ z ∈ outcomes Z, r z p.1 p.2
  have hr : ∀ z x y, 0 ≤ r z x y := fun z x y =>
    div_nonneg (mul_nonneg (mass_nonneg _ _ _) (mass_nonneg _ _ _)) (mass_nonneg _ _ _)
  have hq : ∑ p ∈ outcomes (pair X Y), q p ≤ 1 := by
    have hsub : outcomes (pair X Y) ⊆ outcomes X ×ˢ outcomes Y := by
      intro w hw
      obtain ⟨ω, -, rfl⟩ := mem_image.mp hw
      exact mem_product.mpr ⟨realized X ω, realized Y ω⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub
      (f := q) (fun _ _ _ => sum_nonneg (fun _ _ => hr _ _ _)))
    unfold q
    rw [sum_comm, ← sum_mass P Z]
    apply sum_le_sum
    intro z hz
    have hz' : 0 < mass P Z z := by
      obtain ⟨ω,-,rfl⟩ := mem_image.mp hz
      exact mass_pos P Z ω
    rw [sum_product]
    unfold r
    simp_rw [div_eq_mul_inv, ← sum_mul]
    rw [← sum_mul_sum, marginal, marginal, mul_assoc, mul_inv_cancel₀ hz'.ne', mul_one]
  have hle : ∀ ω, r (Z ω) (X ω) (Y ω) ≤ q (pair X Y ω) := fun ω =>
    single_le_sum (f := fun z => r z (X ω) (Y ω)) (fun _ _ => hr _ _ _) (realized Z ω)
  have hpos : ∀ ω, 0 < r (Z ω) (X ω) (Y ω) := fun ω =>
    div_pos (mul_pos (mass_pos P (pair Z X) ω) (mass_pos P (pair Z Y) ω)) (mass_pos P Z ω)
  apply (reference P _ q (fun ω => (hpos ω).trans_le (hle ω)) hq).trans
  unfold H
  rw [← neg_add, neg_sub_neg, ← sum_add_distrib, neg_le, neg_sub,
    ← sum_sub_distrib]
  apply sum_le_sum
  intro ω _
  rw [← mul_add, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (P.positive ω).le
  rw [← Real.log_mul (mass_pos P (pair Z X) ω).ne' (mass_pos P (pair Z Y) ω).ne',
    ← Real.log_div (mul_pos (mass_pos P (pair Z X) ω) (mass_pos P (pair Z Y) ω)).ne'
      (mass_pos P Z ω).ne']
  exact Real.log_le_log (hpos ω) (hle ω)

lemma pair_swap (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) :
    H P (pair X Y) = H P (pair Y X) := by
  apply le_antisymm <;> apply entropy_mono <;>
    simp only [pair, Prod.mk.injEq, and_comm] <;> exact fun _ _ h => h

lemma entropy_const (P : Walk.Law Ω) : H P (fun _ => ()) = 0 := by
  simp [H, mass, P.total]

theorem entropy_pair_le (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) :
    H P (pair X Y) ≤ H P X + H P Y := by
  have h := common_information P X Y (fun _ => ())
  rw [entropy_const, sub_zero] at h
  exact h.trans (add_le_add
    (entropy_mono P _ _ (fun _ _ e => Prod.ext rfl e))
    (entropy_mono P _ _ (fun _ _ e => Prod.ext rfl e)))

theorem cond_le_decoding (P : Walk.Law Ω) (Z : Ω → γ) (Y : Ω → α) (E : Ω → β)
    (h : ∀ i j, Y i = Y j → E i = E j → Z i = Z j) :
    cond P Z Y ≤ H P E := by
  have hm : H P (pair Y Z) ≤ H P (pair Y E) := by
    apply entropy_mono
    intro i j he
    obtain ⟨hy,he⟩ := Prod.mk.inj he
    exact Prod.ext hy (h i j hy he)
  unfold cond
  linarith [entropy_pair_le P Y E]

/-- Each matching determines the value Z after recording a residual E or F.
The residuals may be arbitrarily correlated with the two lists. -/
theorem two_matchings (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (E : Ω → δ) {ε : Type*} [DecidableEq ε] (F : Ω → ε)
    (hx : ∀ i j, X i = X j → E i = E j → Z i = Z j)
    (hy : ∀ i j, Y i = Y j → F i = F j → Z i = Z j) :
    H P Z ≤ info P X Y + Real.log (outcomes E).card + Real.log (outcomes F).card := by
  have h := common_information P X Y Z
  rw [pair_swap P Z X, pair_swap P Z Y] at h
  have a := (cond_le_decoding P _ _ _ hx).trans (entropy_le_log_card P E)
  have b := (cond_le_decoding P _ _ _ hy).trans (entropy_le_log_card P F)
  unfold cond at a b
  unfold info
  linarith

/-- The entropy of a canonical input support is controlled by the
revealed support, the shuffled output, the partner sum and the error sum. -/
theorem support_entropy (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) (X₀ : Ω → γ)
    (Z : Ω → δ) {ε : Type*} [DecidableEq ε] (E : Ω → ε)
    (decodes : ∀ i j, Y i = Y j → Z i = Z j → E i = E j → X i = X j) :
    H P X ≤ Real.log (outcomes X₀).card + condInfo P X Y X₀ + H P Z +
      Real.log (outcomes E).card := by
  have a := entropy_mono P X (pair X₀ X) (fun _ _ h => (Prod.mk.inj h).2)
  have h := cond_le_decoding P X (pair X₀ Y) (pair Z E)
    (fun i j e f => decodes i j (Prod.mk.inj e).2 (Prod.mk.inj f).1 (Prod.mk.inj f).2)
  unfold condInfo cond
  unfold cond at h
  linarith [entropy_pair_le P Z E, entropy_le_log_card P E, entropy_le_log_card P X₀]

end Green27.Entropy
