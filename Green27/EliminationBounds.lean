import Green27.EliminationRound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr

/-!
# Elimination schedules and coefficient bounds

A one-step decrease gives both a bound on the number of rounds and
a geometric sum for the marks. The latter only uses the lower cutoff
on the active count at the start of a round.
-/

namespace Green27.Elimination
open Finset Real
noncomputable section

/-- The active count before and after a round, and the number of fresh marks. -/
structure RoundSize (M : ℝ) (before after marks : ℕ) : Prop where
  shrink : 46 * after ≤ 45 * before
  budget : (marks : ℝ) * Real.sqrt before ≤ 60*M

/-- The one-step construction gives both numerical controls with the
same bound M on the active and named alphabets. -/
theorem round_estimate {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (A : Finset V) (f : V → V → Option W)
    (R : Finset V → Finset W → V → V → Prop)
    (terminal : Finset V → Finset W → V → Prop)
    (ha : 3 ≤ Fintype.card V)
    (hs : ∀ S T i j, R S T i j → R S T j i)
    (hc : ∀ i ∉ A, Covered (R ∅ ∅) (terminal ∅ ∅) i)
    (hrow : ∀ i ∈ A, ∀ j ∈ A, j ≠ i → ∀ (S : Finset V) (T : Finset W),
      (∀ w, f i j = some w → w ∈ T) →
      (i ∈ S → Covered (R S T) (terminal S T) j) ∧
      (j ∈ S → Covered (R S T) (terminal S T) i))
    {M : ℝ} (hv : (Fintype.card V:ℝ) ≤ M) (hw : (Fintype.card W:ℝ) ≤ M) :
    ∃ (S : Finset V) (T : Finset W) (L : Finset V),
      RoundSize M (Fintype.card V) (Fintype.card V - L.card) (S.card + T.card) ∧
      ∀ i ∈ L, terminal S T i ∨ ∃ j ∉ L, R S T i j := by
  obtain ⟨S,T,hcost,L,hl,hmerge⟩ := elimination_round A f R terminal ha hs hc hrow
  refine ⟨S,T,L,⟨by omega,?_⟩,hmerge⟩
  have hp : 0 < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (show 0 < Fintype.card V by omega))
  rw [Nat.cast_add]
  linarith only [(le_div_iff₀ hp).mp hcost,hv,hw]

/-- A schedule with k rounds. The i-th round starts with a i active blocks
and consumes m i marks. The exit count a k may be zero. -/
def Schedule (M L : ℝ) (a m : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i < k, L ≤ (a i:ℝ) ∧ RoundSize M (a i) (a (i+1)) (m i)

variable {M L C : ℝ} {a m : ℕ → ℕ} {k : ℕ}

private lemma shrink_sqrt {x y : ℕ} (h : 46*y ≤ 45*x) :
    √(y:ℝ) ≤ (91/92)*√(x:ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hr : 46*(y:ℝ) ≤ 45*(x:ℝ) := by exact_mod_cast h
  linarith [Nat.cast_nonneg (α:=ℝ) x]

private theorem weighted_marks (hM : 0 ≤ M) (ha : Schedule M L a m (k+1)) :
    (∑ i ∈ range (k+1), (m i:ℝ)) * √(a k:ℝ) ≤ 5520*M := by
  induction k with
  | zero =>
    rw [sum_range_succ,sum_range_zero, zero_add]
    linarith [(ha 0 (by omega)).2.budget]
  | succ k ih =>
    have hprev := ih (fun i hi => ha i (by omega))
    have hdec := shrink_sqrt (ha k (by omega)).2.shrink
    have hmul := mul_le_mul_of_nonneg_left hdec
      (show 0 ≤ ∑ i ∈ range (k+1), (m i:ℝ) by positivity)
    rw [sum_range_succ,add_mul]
    linarith only [hmul,hprev,(ha (k+1) (by omega)).2.budget]

/-- The sum of inverse-square-root costs is controlled by the last cutoff. -/
theorem Schedule.marks (ha : Schedule M L a m k) (hM : 0 ≤ M) (hL : 0 < L) :
    (∑ i ∈ range k, (m i:ℝ)) ≤ 5520*M / √L := by
  cases k with
  | zero => rw [sum_range_zero]; positivity
  | succ k =>
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hL)).mpr
    exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha k (by omega)).1)
      (by positivity)) (weighted_marks hM ha)

private theorem start_size (ha : Schedule M L a m (k+1)) :
    (46/45:ℝ)^k * (a k:ℝ) ≤ a 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i hi => ha i (by omega))
    have he : 46 * (a (k+1) : ℝ) ≤ 45 * (a k:ℝ) := by
      exact_mod_cast (ha k (by omega)).2.shrink
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith : 46/45*(a (k+1):ℝ) ≤ (a k:ℝ))
      (by positivity : 0 ≤ (46/45:ℝ)^k)).trans hprev

/-- The round count is bounded independently of the scale if the initial
number of blocks is a bounded multiple of the cutoff. -/
theorem Schedule.rounds (ha : Schedule M L a m k) (hL : 0 < L)
    (hc : 1 ≤ C) (hstart : (a 0:ℝ) ≤ C*L) :
    (k:ℝ) ≤ 1 + Real.log C / Real.log (46/45) := by
  have hp : 0 < Real.log (46/45) := Real.log_pos (by norm_num)
  cases k with
  | zero =>
    rw [Nat.cast_zero]
    have := Real.log_nonneg hc
    positivity
  | succ k =>
    have hpow : (46/45:ℝ)^k ≤ C := by
      apply le_of_mul_le_mul_right _ hL
      exact (mul_le_mul_of_nonneg_left (ha k (by omega)).1 (by positivity)).trans
        ((start_size ha).trans hstart)
    have he := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at he
    rw [Nat.cast_succ,add_comm (k:ℝ)]
    exact add_le_add_right ((le_div_iff₀ hp).mpr he) 1

/-- Take r = n^(1/100). All powers in the six exceptional phases
then have integer exponents. -/
def phase (r : ℝ) (i : ℕ) := r^98 * (3/r)^(2^i)

theorem phase_start {r : ℝ} (hr : 0 < r) : phase r 0 = 3*r^97 := by
  unfold phase
  rw [pow_zero,pow_one]
  field_simp

theorem phase_step {r : ℝ} (hr : 0 < r) (i : ℕ) :
    phase r (i+1) = (phase r i / r^49)^2 := by
  unfold phase
  rw [pow_succ 2, pow_mul]
  field_simp

theorem phase_finish {r : ℝ} (hr : 81 ≤ r) : phase r 6 ≤ r^50 := by
  have hr' : 0 < r := by linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 81) hr 16
  have he : phase r 6 = 81^16 * r^34 := by
    unfold phase
    rw [show (2:ℕ)^6 = 64 by decide, div_pow]
    field_simp
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ r^34)).trans_eq
    (by rw [← pow_add])

private theorem phase_cost {r g : ℝ} (hr : 0 < r) (hg : 0 ≤ g) (i : ℕ)
    (hs : Schedule (phase r i + g) (max (phase r (i+1)) (r^50)) a m k) :
    (∑ j ∈ range k, (m j:ℝ)) ≤ 5520 * (r^49 + g/r^25) := by
  let L := max (phase r (i+1)) (r^50)
  have hpos : 0 < phase r i := by unfold phase; positivity
  have hL : 0 < L := lt_of_lt_of_le (by positivity : 0 < r^50) (le_max_right _ _)
  have hl : phase r i / r^49 ≤ √L := by
    apply (Real.le_sqrt (by positivity) hL.le).mpr
    rw [← phase_step hr]
    exact le_max_left _ _
  have hrL : r^25 ≤ √L := by
    apply (Real.le_sqrt (by positivity) hL.le).mpr
    rw [← pow_mul]
    exact le_max_right _ _
  have h1 := (div_le_iff₀ (by positivity : 0 < r^49)).mp hl
  have h2 := mul_le_mul_of_nonneg_left hrL (by positivity : 0 ≤ g/r^25)
  rw [div_mul_cancel₀ _ (by positivity : r^25 ≠ 0)] at h2
  refine (hs.marks (by positivity) hL).trans ?_
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hL)).mpr
  linarith only [h1,h2]

/-- Mark count in all six exceptional phases. Phases after termination
can be represented by schedules of length zero. -/
theorem exceptional_marks {r g : ℝ} (hr : 0 < r) (hg : 0 ≤ g)
    (a m : ℕ → ℕ → ℕ) (k : ℕ → ℕ)
    (hs : ∀ i < 6, Schedule (phase r i + g) (max (phase r (i+1)) (r^50)) (a i) (m i) (k i)) :
    ∑ i ∈ range 6, ∑ j ∈ range (k i), (m i j:ℝ) ≤ 33120 * (r^49 + g/r^25) := by
  refine (sum_le_card_nsmul _ _ (5520 * (r^49 + g/r^25))
    (fun i hi => phase_cost hr hg i (hs i (mem_range.mp hi)))).trans ?_
  rw [card_range,nsmul_eq_mul]
  norm_num
  linarith

/-- Active blocks from the previous phase are precisely the input to the next.
The estimates below also allow losing additional blocks at a phase boundary. -/
theorem phase_chain_rounds {r g : ℝ} (hr : 81 ≤ r) (a m : ℕ → ℕ → ℕ) (k : ℕ → ℕ)
    (hs : ∀ i < 6, Schedule (phase r i + g) (max (phase r (i+1)) (r^50)) (a i) (m i) (k i))
    (hstart : ∀ i < 6, (a i 0 : ℝ) ≤ phase r i) :
    ∑ i ∈ range 6, (k i:ℝ) ≤ 6*(1 + 48*Real.log r / Real.log (46/45)) := by
  have hr1 : 1 ≤ r := by linarith
  have hr' : 0 < r := by linarith
  refine (sum_le_card_nsmul _ _ (1+Real.log (r^48) / Real.log (46/45)) ?_).trans ?_
  · intro i hi
    have hp : (3/r)^(2^i) ≤ 1 := pow_le_one₀ (by positivity)
      ((div_le_iff₀ hr').mpr (by linarith))
    have hx : phase r i ≤ r^98 := mul_le_of_le_one_right (by positivity) hp
    apply (hs i (mem_range.mp hi)).rounds (lt_of_lt_of_le
      (by positivity : 0 < r^50) (le_max_right _ _)) (one_le_pow₀ hr1)
    refine (hstart i (mem_range.mp hi)).trans (hx.trans ?_)
    exact le_trans (le_of_eq (show r^98 = r^48*r^50 by rw [← pow_add]))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  · rw [card_range,nsmul_eq_mul,Real.log_pow]
    norm_num

/-- Active threshold at dyadic level 2^j. -/
def cutoff (D : ℝ) (j : ℕ) := D * ((2:ℝ)^j)^3

private theorem cutoff_sqrt {D : ℝ} (hD : 0 < D) (j : ℕ) :
    √D * 2^j ≤ √(cutoff D j) := by
  unfold cutoff
  rw [Real.sqrt_mul hD.le]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide))

/-- The total number of marks in descending elimination is bounded by
a geometric series, uniformly in the number of levels. -/
theorem level_marks {D : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    (a m : ℕ → ℕ → ℕ) (k : ℕ → ℕ) (J : ℕ)
    (hs : ∀ j < J, Schedule M (cutoff D j) (a j) (m j) (k j)) :
    (∑ j ∈ range J, ∑ i ∈ range (k j), (m j i:ℝ)) ≤ 11040*M/√D := by
  have hcoef : (0:ℝ) ≤ 5520*M/√D := by positivity
  calc
    _ ≤ ∑ j ∈ range J, 5520*M/√D * (1/2:ℝ)^j := by
      apply sum_le_sum
      intro j hj
      have hp : 0 < cutoff D j := by unfold cutoff; positivity
      refine ((hs j (mem_range.mp hj)).marks hM hp).trans ?_
      refine (div_le_div₀ (by positivity) le_rfl (by positivity)
        (cutoff_sqrt hD j)).trans_eq ?_
      rw [div_pow,one_pow,div_mul_eq_div_div,div_eq_mul_one_div (_ / _)]
    _ ≤ _ := by
      rw [← mul_sum]
      have hgeom : ∑ j ∈ range J, (1/2:ℝ)^j ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
        rw [show ((1/2:ℝ)^J - 1) / (1/2 - 1) = 2 - 2*(1/2:ℝ)^J by ring]
        linarith [show 0 ≤ (1/2:ℝ)^J by positivity]
      exact (mul_le_mul_of_nonneg_left hgeom hcoef).trans_eq (by ring)

def roundsPerLevel (C : ℝ) : ℕ := ⌈1 + Real.log C / Real.log (46/45)⌉₊

def beta (C : ℝ) : ℕ := 1 + 4*roundsPerLevel C

theorem Schedule.level_rounds (ha : Schedule M L a m k) (hL : 0 < L)
    (hc : 1 ≤ C) (hstart : (a 0:ℝ) ≤ C*L) : k ≤ roundsPerLevel C :=
  Nat.cast_le (α:=ℝ) |>.mp ((ha.rounds hL hc hstart).trans (Nat.le_ceil _))

private theorem level_growth (R k : ℕ) (c : ℕ → ℕ) (hk : k ≤ R)
    (hc : ∀ i < k, c (i+1) ≤ 9*c i) : c k ≤ 9^R * c 0 := by
  have grow (n : ℕ) (hn : n ≤ k) : c n ≤ 9^n * c 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (hc n hn).trans (Nat.mul_le_mul_left _ (ih (by omega)))
  exact (grow k le_rfl).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))

/-- A difference of frequency v = 2^j first becomes active at level j.
The simultaneous merge at a level doubles its count, each round multiplies
it by at most nine, and reading the final stored formula costs a factor two. -/
theorem occurrences {D : ℝ} (hD : 0 < D) (hc : 1 ≤ C)
    (a m c : ℕ → ℕ → ℕ) (k : ℕ → ℕ) (j L₀ : ℕ)
    (hs : ∀ l ≤ j, Schedule M (cutoff D l) (a l) (m l) (k l))
    (hstart : ∀ l ≤ j, (a l 0:ℝ) ≤ C * cutoff D l)
    (hinit : c j 0 ≤ 4*L₀)
    (hround : ∀ l ≤ j, ∀ i < k l, c l (i+1) ≤ 9*c l i)
    (hmerge : ∀ l < j, c l 0 ≤ 2*c (l+1) (k (l+1))) :
    2*c 0 (k 0) ≤ 4*L₀ * 2^beta C * (2^j)^beta C := by
  let R := roundsPerLevel C
  let F := 2 * 9^R
  have hstep (l : ℕ) (hl : l ≤ j) : 2 * c l (k l) ≤ F * c l 0 := by
    have hk : k l ≤ R := (hs l hl).level_rounds (by unfold cutoff; positivity) hc (hstart l hl)
    rw [show F = 2 * 9^R from rfl,mul_assoc]
    exact Nat.mul_le_mul_left 2 (level_growth R (k l) (c l) hk (hround l hl))
  have hloop (l : ℕ) (hl : l ≤ j) : 2 * c 0 (k 0) ≤ F^(l+1) * c l 0 := by
    induction l with
    | zero => simpa using hstep 0 hl
    | succ l ih =>
      have hlocal := (hmerge l hl).trans (hstep (l+1) hl)
      rw [pow_succ,mul_assoc]
      exact (ih (by omega)).trans (Nat.mul_le_mul_left _ hlocal)
  have hF : F ≤ 2 ^ beta C := by
    unfold beta
    rw [pow_add,pow_mul,pow_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 9 ≤ 2^4) R)
  have hfinal := (hloop j le_rfl).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left hF (j+1)) hinit)
  rw [pow_succ, ← pow_mul,Nat.mul_comm (beta C) j,pow_mul] at hfinal
  exact hfinal.trans_eq (by ring)

end
end Green27.Elimination
