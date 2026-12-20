import Green27.Ternary
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The two progressions for base three. Rounding down lets us use the same
digit bound both for consecutive indices and for steps of length k.
-/

namespace Green27

namespace TernaryProgressions

variable {p N k : ℕ}

/-- The first index is zero and the corresponding quotient is the modulus. -/
def q (p i : ℕ) : ℤ := (p / 3 ^ i : ℕ)

def R (p k i : ℕ) : ℤ := q p i - q p (i + (k - 1))

def Y (p i : ℕ) : ℤ := -q p i

lemma digit (p i : ℕ) :
    0 ≤ q p i - 3 * q p (i+1) ∧ q p i - 3 * q p (i+1) ≤ 2 := by
  simp only [q, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

lemma consecutive (p k i : ℕ) :
    -2 ≤ 3 * R p k (i+1) - R p k i ∧ 3 * R p k (i+1) - R p k i ≤ 2 := by
  have h := digit p i
  have h' := digit p (i + (k - 1))
  unfold R
  rw [show i + 1 + (k-1) = i + (k-1) + 1 by omega]
  omega

lemma jump (p i : ℕ) (hk : 2 ≤ k) :
    0 ≤ 3 * Y p (i+k) - (Y p i + R p k i) ∧
    3 * Y p (i+k) - (Y p i + R p k i) ≤ 2 := by
  have h := digit p (i + (k - 1))
  rw [show i + (k - 1) + 1 = i + k by omega] at h
  unfold R Y
  omega

lemma end_bounds (hn : Nat.log 3 p = N + 2) (hp : 0 < p) (hk : 2 ≤ k) :
    (-26 ≤ Y p N ∧ Y p N ≤ -9) ∧ 6 ≤ R p k N ∧ R p k N ≤ 26 := by
  have hlow : 9 ≤ p / 3 ^ N := by
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
    have h := Nat.pow_log_le_self 3 hp.ne'
    rw [hn, pow_add] at h
    exact h
  have hhi : p / 3 ^ N < 27 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    rw [hn, show (N+2).succ = N + 3 by omega, pow_add] at h
    exact h
  have hmono : q p (N + (k-1)) ≤ q p (N+1) := by
    unfold q
    norm_cast
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)) (by positivity)
  have hd := digit p N
  have hz : 0 ≤ q p (N + (k-1)) := by unfold q; positivity
  have hq : 9 ≤ q p N ∧ q p N ≤ 26 := by unfold q; omega
  unfold R Y
  omega

/-- The index N % k starts the subsequence ending exactly at N. -/
def seed (p N k : ℕ) : Finset (ZMod p) :=
  ((Finset.range (N+1)).image fun i => (R p k i : ZMod p)) ∪
  ((Finset.range k).image fun j => (Y p j : ZMod p)) ∪
  ((Finset.range (N/k+1)).image fun j => (Y p (N%k + j*k) : ZMod p)) ∪
  ((Finset.Icc (Y p N) (R p k N)).image fun z : ℤ => (z : ZMod p))

lemma mem_R {i : ℕ} (hi : i ≤ N) : (R p k i : ZMod p) ∈ seed p N k :=
  Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

lemma mem_Y {j : ℕ} (hj : j < k) : (Y p j : ZMod p) ∈ seed p N k :=
  Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

lemma mem_Y_jump {a : ℕ} (ha : a ≤ N / k) :
    (Y p (N%k + a*k) : ZMod p) ∈ seed p N k :=
  Finset.mem_union_left _ <| Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩

lemma mem_interval {z : ℤ} (hlo : Y p N ≤ z) (hhi : z ≤ R p k N) :
    (z : ZMod p) ∈ seed p N k :=
  Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hlo,hhi⟩, rfl⟩

lemma seed_card_le (hn : Nat.log 3 p = N + 2) (hp : 0 < p) (hk : 2 ≤ k) :
    (seed p N k).card ≤ N + k + N / k + 55 := by
  have h := end_bounds hn hp hk
  have interval : (Finset.Icc (Y p N) (R p k N)).card ≤ 53 := by
    rw [Int.card_Icc]
    omega
  unfold seed
  apply (Finset.card_union_le _ _).trans
  apply le_trans (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
    interval)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Finset.card_image_le
    Finset.card_image_le) le_rfl) le_rfl)
  simp only [Finset.card_range]
  omega

private def Witness (C : Finset (ZMod p)) (x : ZMod p) : Prop :=
  ∃ u ∈ C, ∃ v ∈ C, ∃ w ∈ C, x + x + x = u + v + w ∧ ¬ (u = x ∧ v = x ∧ w = x)

/-- Strict interior points use their two neighbors and themselves. -/
private lemma interior (hp : 1 < p) (z : ℤ) (hl : Y p N < z) (hr : z < R p k N) :
    Witness (seed p N k) (z : ZMod p) := by
  have : Fact (1 < p) := ⟨hp⟩
  refine ⟨(z+1 : ℤ), mem_interval (by omega) (by omega),
    (z-1 : ℤ), mem_interval (by omega) (by omega), z, mem_interval hl.le hr.le, ?_, ?_⟩
  · push_cast
    abel
  · rintro ⟨h, -, -⟩
    push_cast at h
    exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

private lemma with_digit (hp : 1 < p)
    (hl : Y p N ≤ -3) (hr : 3 ≤ R p k N)
    (x u v : ℤ) (hu : (u : ZMod p) ∈ seed p N k) (hv : (v : ZMod p) ∈ seed p N k)
    (lo : -2 ≤ 3*x-(u+v)) (hi : 3*x-(u+v) ≤ 2) :
    Witness (seed p N k) (x : ZMod p) := by
  let z := 3*x - (u+v)
  by_cases he : (z : ZMod p) = x
  · rw [← he]
    exact interior hp z (by dsimp [z]; omega) (by dsimp [z]; omega)
  · refine ⟨u, hu, v, hv, z, mem_interval (by dsimp [z]; omega) (by dsimp [z]; omega), ?_,
       fun h => he h.2.2⟩
    have hz : x + x + x = u + v + z := by unfold z; omega
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hz

lemma ternary_seed (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (hk : 2 ≤ k) :
    Ternary (seed p N k) := by
  have hb := end_bounds hn (by omega) hk
  have hl : Y p N ≤ -3 := by omega
  have hr : 3 ≤ R p k N := by omega
  have hzero : ((0 : ℤ) : ZMod p) ∈ seed p N k := mem_interval (by omega) (by omega)
  have hY : ∀ j < k, Witness (seed p N k) (Y p j : ZMod p) := by
    rintro (_ | j) hj
    · have e : (Y p 0 : ZMod p) = (0 : ℤ) := by
        simp [Y, q]
      rw [e]
      exact interior hp 0 (by omega) (by omega)
    · apply with_digit hp hl hr _ (Y p j) 0 (mem_Y (by omega)) hzero
      all_goals have := digit p j; unfold Y; omega
  have hR : ∀ i ≤ N, Witness (seed p N k) (R p k i : ZMod p) := by
    rintro (_ | i) hi
    · have e : (R p k 0 : ZMod p) = Y p (k-1) := by
        simp [R, Y, q]
      rw [e]
      exact hY _ (by omega)
    · apply with_digit hp hl hr _ (R p k i) 0 (mem_R (by omega)) hzero
      all_goals have := consecutive p k i; omega
  have hJ : ∀ a ≤ N/k, Witness (seed p N k) (Y p (N%k + a*k) : ZMod p) := by
    rintro (_ | a) ha
    · rw [Nat.zero_mul, Nat.add_zero]
      exact hY _ (Nat.mod_lt _ (by omega))
    · have hil : N % k + a * k ≤ N :=
        calc
          _ ≤ N % k + (N / k) * k :=
            Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) _
          _ = _ := Nat.mod_add_div' N k
      rw [Nat.succ_mul, ← Nat.add_assoc]
      apply with_digit hp hl hr _ _ _ (mem_Y_jump (a := a) (by omega)) (mem_R hil)
      all_goals have := jump p (N%k + a*k) hk; omega
  intro x hx
  change Witness (seed p N k) x
  simp only [seed, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hx
  rcases hx with ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨z, ⟨zl,zu⟩, rfl⟩
  · exact hR i (by omega)
  · exact hY j hj
  · exact hJ a (by omega)
  · rcases zl.eq_or_lt with ez | hz
    · rw [← ez]
      simpa only [Nat.mod_add_div'] using hJ (N / k) le_rfl
    · rcases zu.eq_or_lt with ez | hz'
      · rw [ez]; exact hR N le_rfl
      · exact interior hp z hz hz'

lemma seed_card_ge (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (hk : 2 ≤ k) :
    2 ≤ (seed p N k).card := by
  have : Fact (1 < p) := ⟨hp⟩
  have hb := end_bounds hn (by omega) hk
  apply Finset.one_lt_card.mpr
  exact ⟨((0 : ℤ) : ZMod p), mem_interval (by omega) (by omega),
    ((1 : ℤ) : ZMod p), mem_interval (by omega) (by omega), by simp⟩

lemma seed_card_bound (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (hN : 2 ≤ N) :
    ((seed p N (Nat.sqrt N + 1)).card : ℝ) ≤
       Real.logb 3 p + 2 * Real.sqrt (Real.logb 3 p) + 54 := by
  have hs : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
  have hq : N / (Nat.sqrt N + 1) < Nat.sqrt N + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_succ_sqrt N)
  have hcard : (seed p N (Nat.sqrt N + 1)).card ≤ Nat.log 3 p + 2 * Nat.sqrt N + 54 := by
    have h := seed_card_le hn (by omega) (show 2 ≤ Nat.sqrt N + 1 by omega)
    omega
  have hlog : (Nat.log 3 p : ℝ) ≤ Real.logb 3 p := by
    simpa only [Nat.cast_ofNat] using Real.natLog_le_logb p 3
  have hr : (Nat.sqrt N : ℝ) ≤ Real.sqrt (Real.logb 3 p) := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ hlog
    exact_mod_cast (Nat.sqrt_le' N).trans (show N ≤ Nat.log 3 p by omega)
  calc
    _ ≤ ((Nat.log 3 p : ℝ) + 2 * Nat.sqrt N + 54) := by exact_mod_cast hcard
    _ ≤ _ := by linarith

end TernaryProgressions

/-- A weakly ternary-balanced set of nearly minimal size, with an explicit remainder. -/
theorem small_ternary_set (p : ℕ) (hp : 81 ≤ p) :
    ∃ C : Finset (ZMod p), 2 ≤ C.card ∧ Ternary C ∧
      (C.card : ℝ) ≤ Real.logb 3 p + 2 * Real.sqrt (Real.logb 3 p) + 54 := by
  have hl : 4 ≤ Nat.log 3 p :=
    Nat.le_log_of_pow_le (by decide) (show 3 ^ 4 ≤ p by omega)
  let N := Nat.log 3 p - 2
  have hn : Nat.log 3 p = N + 2 := by unfold N; omega
  have hs : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
  have hk : 2 ≤ Nat.sqrt N + 1 := by omega
  exact ⟨TernaryProgressions.seed p N (Nat.sqrt N+1),
    TernaryProgressions.seed_card_ge hn (by omega) hk,
    TernaryProgressions.ternary_seed hn (by omega) hk,
    TernaryProgressions.seed_card_bound hn (by omega) (by omega)⟩

open scoped Pointwise

theorem ternary_upper (p : ℕ) (hp : p.Prime) (hp81 : 81 ≤ p) :
    ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ NoUniqueSums A ∧
      (A.card : ℝ) ≤ (Real.logb 3 p)^2/2 + 2 * Real.logb 3 p * Real.sqrt (Real.logb 3 p)
        + 2000 * Real.logb 3 p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨C, hc, ht, hn⟩ := small_ternary_set p hp81
  refine ⟨C+C, hc.trans Finset.card_le_card_add_self, ternary_add_self (by omega) ht, ?_⟩
  let T := Real.logb 3 p
  have hT : 4 ≤ T := by
    have h : 4 ≤ Nat.log 3 p :=
      Nat.le_log_of_pow_le (by decide) (show 3 ^ 4 ≤ p by omega)
    have hlog : (Nat.log 3 p : ℝ) ≤ T := by
      simpa only [T, Nat.cast_ofNat] using Real.natLog_le_logb p 3
    exact le_trans (by exact_mod_cast h) hlog
  have hsq := Real.sq_sqrt (show 0 ≤ T by linarith)
  have hroot : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hcard : 2 * ((C+C).card : ℝ) ≤ (C.card : ℝ) * (C.card+1 : ℝ) := by
    exact_mod_cast card_add_self_le C
  have hquad : (C.card : ℝ) * (C.card+1 : ℝ) ≤
      (T + 2 * Real.sqrt T + 54) * (T + 2 * Real.sqrt T + 54 + 1) :=
    mul_le_mul hn (add_le_add_left hn 1) (by positivity) (by exact le_trans (by positivity) hn)
  change ((C+C).card : ℝ) ≤ T^2/2 + 2*T*Real.sqrt T + 2000*T
  linarith only [hcard.trans hquad, hT, hroot, hsq]

end Green27
