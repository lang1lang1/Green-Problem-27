import Green27.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A quadratic logarithmic upper bound from the successive binary quotients of the modulus. -/

namespace Green27

open scoped Pointwise

namespace Binary

/-- All nonzero quotients of p by powers of 2, reduced modulo p. -/
def quotients (p : ℕ) : Finset (ZMod p) :=
  (Finset.range (Nat.log 2 p + 1)).image fun i => ((p / 2 ^ i : ℕ) : ZMod p)

def seed (p : ℕ) : Finset (ZMod p) := quotients p ∪ -quotients p

variable {p : ℕ}

private lemma mem_quotients {i : ℕ} (hi : i ≤ Nat.log 2 p) :
    ((p / 2 ^ i : ℕ) : ZMod p) ∈ quotients p :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩

lemma zero_mem (p : ℕ) : (0 : ZMod p) ∈ seed p := by
  apply Finset.mem_union_left
  simpa using mem_quotients (p := p) (i := 0) (Nat.zero_le _)

lemma one_mem (hp : 0 < p) : (1 : ZMod p) ∈ seed p := by
  have hu : p / 2 ^ Nat.log 2 p = 1 := by
    have hlo : 1 ≤ p / 2 ^ Nat.log 2 p := by
      rw [Nat.le_div_iff_mul_le (by positivity), one_mul]
      exact Nat.pow_log_le_self 2 hp.ne'
    have hhi : p / 2 ^ Nat.log 2 p < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) p
    omega
  apply Finset.mem_union_left
  simpa only [hu, Nat.cast_one] using mem_quotients (p := p) (i := Nat.log 2 p) le_rfl

lemma neg_mem {x : ZMod p} (hx : x ∈ seed p) : -x ∈ seed p := by
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_right _ (Finset.neg_mem_neg h)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp h
    rw [neg_neg]
    exact Finset.mem_union_left _ hy

lemma card_le (p : ℕ) : (seed p).card ≤ 2 * (Nat.log 2 p + 1) := by
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_neg, two_mul]
  exact Nat.add_le_add (Finset.card_image_le.trans (le_of_eq (Finset.card_range _)))
    (Finset.card_image_le.trans (le_of_eq (Finset.card_range _)))

/-- For each positive quotient x, the preceding quotient is 2x or 2x + 1.
The second summand is therefore either zero or minus one. -/
private lemma balanced_quotient (hp : 3 ≤ p) {x : ZMod p} (hx : x ∈ quotients p) :
    ∃ y ∈ seed p, ∃ z ∈ seed p, x + x = y + z ∧ y ≠ x := by
  have : Fact (1 < p) := ⟨by omega⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  cases i with
  | zero =>
    simp only [pow_zero, Nat.div_one, ZMod.natCast_self]
    exact ⟨1, one_mem (by omega), -1, neg_mem (one_mem (by omega)), by simp, one_ne_zero⟩
  | succ i =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    let m := p / 2 ^ i
    have hmem : (m : ZMod p) ∈ seed p :=
      Finset.mem_union_left _ (mem_quotients (by omega))
    have hml : 2 ≤ m := by
      unfold m
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← pow_succ]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hi').trans (Nat.pow_log_le_self 2 (by omega))
    have hmu : m ≤ p := Nat.div_le_self _ _
    have hne : (m : ZMod p) ≠ ((m / 2 : ℕ) : ZMod p) := by
      rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : m / 2 < p)]
      rcases hmu.eq_or_lt with heq | hlt
      · rw [heq, Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt hlt]
        omega
    refine ⟨m, hmem, -((m % 2 : ℕ) : ZMod p), ?_, ?_, hne⟩
    · apply neg_mem
      rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with he | he
      · rw [he, Nat.cast_zero]
        exact zero_mem p
      · rw [he, Nat.cast_one]
        exact one_mem (by omega)
    · change ((m / 2 : ℕ) : ZMod p) + ↑(m / 2) = (m : ZMod p) + -↑(m % 2)
      rw [← sub_eq_add_neg, eq_sub_iff_add_eq, ← Nat.cast_add, ← Nat.cast_add]
      exact congrArg (Nat.cast : ℕ → ZMod p) (by omega)

lemma balanced (hp : 3 ≤ p) :
    ∀ x ∈ seed p, ∃ y ∈ seed p, ∃ z ∈ seed p, x + x = y + z ∧ y ≠ x := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact balanced_quotient hp h
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_neg.mp h
    obtain ⟨y, hy, z, hz, he, hn⟩ := balanced_quotient hp hv
    refine ⟨-y, neg_mem hy, -z, neg_mem hz, ?_, fun eq => hn (neg_injective eq)⟩
    rw [← neg_add, ← neg_add, he]

lemma card_ge (hp : 3 ≤ p) : 2 ≤ (seed p).card := by
  have : Fact (1 < p) := ⟨by omega⟩
  exact Finset.one_lt_card.mpr ⟨0, zero_mem p, 1, one_mem (by omega), zero_ne_one⟩

lemma double_injective (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ x y : ZMod p, x + x = y + y → x = y := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp3))
  intro x y he
  rw [← two_mul, ← two_mul] at he
  exact mul_left_cancel₀ h2 he

lemma card_bound (hp : 3 ≤ p) :
    ((seed p).card : ℝ) ≤ 4 / Real.log 2 * Real.log p := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : Real.log 2 ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ p by omega))
  have hlog : (Nat.log 2 p : ℝ) ≤ Real.log p / Real.log 2 := by
    simpa only [Nat.cast_ofNat, Real.logb] using Real.natLog_le_logb p 2
  have hc : ((seed p).card : ℝ) ≤ 2 * ((Nat.log 2 p : ℝ) + 1) := by
    exact_mod_cast card_le p
  have h1 : 1 ≤ Real.log p / Real.log 2 := (one_le_div hl).mpr hm
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

end Binary

/-- An explicit quadratic logarithmic upper bound, valid from the prime three onwards. -/
theorem prime_upper :
    ∃ K : ℝ, 0 < K ∧
      ∀ p : ℕ, p.Prime → 3 ≤ p →
        ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ NoUniqueSums A ∧
          (A.card : ℝ) ≤ K * (Real.log p)^2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 / Real.log 2) ^ 2, by positivity, ?_⟩
  intro p hp hp3
  refine ⟨Binary.seed p + Binary.seed p,
    (Binary.card_ge hp3).trans Finset.card_le_card_add_self,
    balanced_add_self_odd (Binary.double_injective hp hp3) (Binary.balanced hp3), ?_⟩
  calc
    _ ≤ ((Binary.seed p).card : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast Finset.card_add_le (s := Binary.seed p) (t := Binary.seed p)
    _ ≤ (4 / Real.log 2 * Real.log p) ^ 2 := pow_le_pow_left₀ (by positivity)
      (Binary.card_bound hp3) _
    _ = _ := mul_pow _ _ _

end Green27
