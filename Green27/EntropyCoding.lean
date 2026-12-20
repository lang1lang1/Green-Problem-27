import Green27.Entropy
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Weighted codes for reconstructing shuffled rows. -/

open Finset
noncomputable section
namespace Green27.Entropy

variable {Ω α β ι : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
  [DecidableEq ι] [Fintype ι] [Fintype β]

theorem conditional_reference (P : Walk.Law Ω) (Y : Ω → α) (X : Ω → β)
    (q : α → β → ℝ) (hq : ∀ a b, 0 ≤ q a b)
    (hp : ∀ ω, 0 < q (Y ω) (X ω))
    (hs : ∀ a ∈ outcomes Y, ∑ b, q a b ≤ 1) :
    cond P X Y ≤ -∑ ω, P.p ω * Real.log (q (Y ω) (X ω)) := by
  let r := fun z : α × β => mass P Y z.1 * q z.1 z.2
  have hi : outcomes (pair Y X) ⊆ outcomes Y ×ˢ univ := by
    intro z hz
    obtain ⟨ω,-,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨realized Y ω, mem_univ _⟩
  have hr : ∑ z ∈ outcomes (pair Y X), r z ≤ 1 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hi (f := r)
      (fun _ _ _ => mul_nonneg (mass_nonneg _ _ _) (hq _ _)))
    rw [sum_product, ← sum_mass P Y]
    apply sum_le_sum
    intro a ha
    dsimp [r]
    rw [← mul_sum]
    exact mul_le_of_le_one_right (mass_nonneg _ _ _) (hs a ha)
  have h := reference P (pair Y X) r
    (fun ω => mul_pos (mass_pos P Y ω) (hp ω)) hr
  have hlog : ∀ ω, P.p ω * Real.log (r (pair Y X ω)) =
      P.p ω * Real.log (mass P Y (Y ω)) + P.p ω * Real.log (q (Y ω) (X ω)) := by
    intro ω
    exact (congrArg (P.p ω * ·) (Real.log_mul (mass_pos P Y ω).ne' (hp ω).ne')).trans
      (mul_add _ _ _)
  simp_rw [hlog, sum_add_distrib] at h
  unfold cond H
  unfold H at h
  linarith only [h]

omit [DecidableEq ι] in
/-- Jensen's inequality aggregated over the input slots and random outcomes. -/
theorem log_weights (P : Walk.Law Ω) (W : Ω → ι → ℝ) (hW : ∀ ω i, 0 < W ω i)
    {B : ℝ} (hB : 0 < B)
    (hm : ∑ ω, P.p ω * (∑ i, W ω i) ≤ (Fintype.card ι : ℝ) * B) :
    ∑ ω, P.p ω * (∑ i, Real.log (W ω i)) ≤ (Fintype.card ι : ℝ) * Real.log B := by
  have h : ∀ ω i, Real.log (W ω i) ≤ Real.log B + W ω i * B⁻¹ - 1 := by
    intro ω i
    have h := Real.log_le_sub_one_of_pos (div_pos (hW ω i) hB)
    rw [Real.log_div (hW ω i).ne' hB.ne', div_eq_mul_inv] at h
    linarith
  have s := sum_le_sum (s := univ) fun ω _ => mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) (fun i _ => h ω i)) (P.positive ω).le
  apply s.trans
  simp_rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
    ← sum_mul, mul_sub, mul_add, ← mul_assoc, sum_sub_distrib, sum_add_distrib]
  simp_rw [← sum_mul, P.total]
  have bound := mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hB.le)
  rw [mul_assoc _ B, mul_inv_cancel₀ hB.ne'] at bound
  linarith

/-- With one coordinate per input row, the reference code may assign
positive probability to tuples that reuse slots. -/
theorem product_code (P : Walk.Law Ω) (Y : Ω → α) (C : Ω → ι → β)
    (w : α → ι → β → ℝ)
    (hn : ∀ y i b, 0 ≤ w y i b) (hp : ∀ ω i, 0 < w (Y ω) i (C ω i))
    {B : ℝ} (hB : 0 < B)
    (hm : ∑ ω, P.p ω * (∑ i, ∑ b, w (Y ω) i b) ≤ (Fintype.card ι : ℝ) * B) :
    cond P C Y ≤ (Fintype.card ι : ℝ) * Real.log B -
      ∑ ω, P.p ω * (∑ i, Real.log (w (Y ω) i (C ω i))) := by
  let W (y : α) (i : ι) := ∑ b, w y i b
  have hW (ω : Ω) (i : ι) : 0 < W (Y ω) i :=
    (hp ω i).trans_le (single_le_sum (f := w (Y ω) i) (fun b _ => hn _ _ _) (mem_univ _))
  let q (y : α) (x : ι → β) := ∏ i, w y i (x i) / W y i
  have hq : ∀ y x, 0 ≤ q y x := fun y x =>
    prod_nonneg (fun i _ => div_nonneg (hn _ _ _) (sum_nonneg (fun b _ => hn _ _ _)))
  have hpq : ∀ ω, 0 < q (Y ω) (C ω) := fun ω =>
    prod_pos (fun i _ => div_pos (hp ω i) (hW ω i))
  have htotal : ∀ y ∈ outcomes Y, ∑ x, q y x ≤ 1 := by
    intro y hy
    obtain ⟨ω,-,rfl⟩ := mem_image.mp hy
    unfold q
    rw [← Fintype.prod_sum (κ := fun _ => β) (fun i b => w (Y ω) i b / W (Y ω) i)]
    apply le_of_eq
    apply prod_eq_one
    intro i _
    simp_rw [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (hW ω i).ne'
  have hlog : ∀ ω, Real.log (q (Y ω) (C ω)) =
      (∑ i, Real.log (w (Y ω) i (C ω i))) - ∑ i, Real.log (W (Y ω) i) := by
    intro ω
    unfold q
    rw [Real.log_prod (fun i _ => (div_pos (hp ω i) (hW ω i)).ne'), ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => Real.log_div (hp ω i).ne' (hW ω i).ne')
  have h := conditional_reference P Y C q hq hpq htotal
  simp_rw [hlog, mul_sub, sum_sub_distrib, neg_sub] at h
  exact h.trans (sub_le_sub (log_weights P (fun ω => W (Y ω)) hW hB hm) le_rfl)

end Green27.Entropy
