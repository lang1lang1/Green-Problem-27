import Green27.Deferred

/-! The exact number of copies of the initial error alphabet in the
last expression. A full phase or activation costs a factor two, a
round costs a factor thirteen. -/

namespace Green27.Elimination
open Finset Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma phases_length (P : Finset G) (Z : ℕ → Finset G) (m : ℕ) (p : ℕ → ℕ) (i : ℕ) :
    (phases P Z m p i).2 = 2^i * 13^(∑ j ∈ range i, p j) * m := by
  induction i with
  | zero => simp [phases]
  | succ i ih =>
    simp only [phases,ih,sum_range_succ,pow_add,pow_succ]
    ring

lemma descent_length (m : ℕ) (k : ℕ → ℕ) (j i : ℕ) :
    error m k j i = 2^i * 13^(∑ t ∈ range i, k (j+t)) * m := by
  induction i generalizing j with
  | zero => simp [error]
  | succ i ih =>
    rw [error,ih, sum_range_succ',pow_add 13,pow_succ 2,Nat.add_zero]
    simp_rw [show ∀ t, j+1+t = j+(t+1) by intro t; omega]
    ac_rfl

def copiesUsed (m : ℕ) (p k : ℕ → ℕ) (i : ℕ) :=
  2^(i+7) * 13^((∑ j ∈ range 6, p j) + ∑ j ∈ range i, k j) * m

theorem finalMarks_eq (d : Alphabet G) (Z : ℕ → Finset G) (m : ℕ) (p k : ℕ → ℕ) (i : ℕ) :
    finalMarks d Z m p k i = copiesUsed m p k i • d.P := by
  unfold finalMarks copiesUsed
  congr 1
  rw [descent_length, phases_length, pow_add, pow_add]
  simp_rw [Nat.zero_add]
  ring

/-- The same multiplicity acts on both lists. The first-list height
is already represented by a inside the starting alphabet. -/
theorem finalMarks_lists {d : Alphabet G} {S T : Finset G} {a b : ℕ}
    (hu : d.P ⊆ a • S + b • T) (Z : ℕ → Finset G) (m : ℕ) (p k : ℕ → ℕ) (i : ℕ) :
    let u := copiesUsed m p k i
    finalMarks d Z m p k i ⊆ (a*u) • S + (b*u) • T := by
  rw [finalMarks_eq]
  have h := nsmul_subset_nsmul_left (n:=copiesUsed m p k i) hu
  rw [nsmul_add,← mul_nsmul,← mul_nsmul] at h
  exact h

theorem copiesUsed_log (m : ℕ) (hm : 1 ≤ m) (p k : ℕ → ℕ) (i R : ℕ)
    (hk : ∀ j < i, k j ≤ R) :
    log (copiesUsed m p k i) ≤ (i+7:ℝ)*log 2 +
      ((∑ j ∈ range 6, (p j:ℝ)) + i * (R:ℝ))*log 13 + log m := by
  have hsum : (∑ j ∈ range i, (k j:ℝ)) ≤ i*(R:ℝ) := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (range i) (fun j => (k j:ℝ)) R
      (fun j hj => Nat.cast_le.mpr (hk j (mem_range.mp hj)))
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  unfold copiesUsed
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hsum) (log_nonneg (by norm_num)))) le_rfl

end Green27.Elimination
