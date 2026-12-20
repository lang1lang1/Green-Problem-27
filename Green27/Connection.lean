import Green27.GroupingRange
import Green27.FirstList
import Green27.DeferredTrace
import Green27.DeferredMarks
import Green27.Marks
import Green27.External

/-! Combining the initial table, the local substitutions, the two lists
of marks and the walk estimates. -/

open Finset Real
open scoped Pointwise
universe u
noncomputable section
namespace Green27
open Walk Preparation Elimination

def degreeCut (n : ℕ) := ⌈(n:ℝ)^(0.54:ℝ)⌉₊
def roundCut (n : ℕ) := ⌈(n:ℝ)^(0.97:ℝ)⌉₊

lemma card_le_K_sq (n : ℕ) : n ≤ (K n)^2 := by
  have h := pow_le_pow_left₀ (sqrt_nonneg _) (Nat.le_ceil (√(n:ℝ))) 2
  rw [Real.sq_sqrt (by positivity)] at h
  unfold K
  exact_mod_cast h

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A : Finset G}

abbrev First (A : Finset G) :=
  Prepared A (degreeCut A.card) (roundCut A.card) (K A.card)

theorem first_bounds (d : First A) (ha : A.Nonempty) :
    (d.p.r:ℝ) ≤ 2*(A.card:ℝ)^(0.03:ℝ) ∧
    (d.p.P.card:ℝ) ≤ 1 + 4*(A.card:ℝ)^(0.46:ℝ) := by
  have hn : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hr : (d.p.r:ℝ) * roundCut A.card ≤ 2*A.card := by
    exact_mod_cast (show d.p.r*roundCut A.card ≤ 2*A.card by
      exact (Nat.le_add_right _ _).trans d.p.rounds)
  have hp : (degreeCut A.card:ℝ) * d.p.P.card ≤ degreeCut A.card + 4*(A.card:ℝ) := by
    exact_mod_cast (show degreeCut A.card*d.p.P.card ≤ degreeCut A.card + 4*A.card by
      exact (Nat.le_add_right _ _).trans d.p.budget)
  have ht : (A.card:ℝ)^(0.97:ℝ) ≤ roundCut A.card := Nat.le_ceil _
  have hd : (A.card:ℝ)^(0.54:ℝ) ≤ degreeCut A.card := Nat.le_ceil _
  constructor
  · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (0.97:ℝ))
    rw [mul_assoc,← Real.rpow_add hn,show (0.03:ℝ)+0.97=1 by norm_num,rpow_one]
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans hr
  · apply le_of_mul_le_mul_left _ ((Real.rpow_pos_of_pos hn _).trans_le hd)
    rw [mul_add,mul_one]
    refine hp.trans (add_le_add le_rfl ?_)
    calc
      _ = (A.card:ℝ)^(0.54:ℝ) * (4*(A.card:ℝ)^(0.46:ℝ)) := by
        rw [mul_left_comm,← Real.rpow_add hn,show (0.54:ℝ)+0.46=1 by norm_num,rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

def original (d : First A) (t j : ℕ) :=
  signed (band d.I Subtype.val d.T (K A.card) t (2^j))

/-- A local elimination trace with the two kinds of labels of Section 6.
The offset counts in the final expression are conclusions, not fields. -/
structure Trace (A : Finset G) (a : Alphabet G) (Q : Finset G) (b L : ℕ) where
  start : Frame G
  middle : Frame G
  finish : Frame G
  p : ℕ → ℕ
  k : ℕ → ℕ
  i : ℕ
  l : ℕ
  m : ℕ
  M : ℝ
  D : ℝ
  H : ℝ
  u : ℕ → ℕ → ℕ
  z : ℕ → ℕ → ℕ
  frozen : Frozen a (start.state A).stored m L
  mpos : 1 ≤ m
  length : L ≤ 2^l
  degree : l+8+2*beta H ≤ b
  offsets : (start.state A).ordinary ⊆ m • a.P
  positive : 0 < D
  entry : 1 ≤ H
  schedule : ∀ j, Schedule M (cutoff D j) (u j) (z j) (k j)
  counts : ∀ j, (u j 0:ℝ) ≤ H*cutoff D j
  phase : Phases A a.P start p 6 middle
  levels : Levels A a.P middle k 0 i finish
  terminal : ∀ y ∈ A, finish.q y ∈ Q

variable {a : Alphabet G} {Q : Finset G} {b L t J : ℕ} {C : ℝ}
def Trace.errors (τ : Trace A a Q b L) : Finset G :=
  finalMarks a (τ.start.state A).stored τ.m τ.p τ.k τ.i

theorem Trace.represent (τ : Trace A a Q b L) (hs : ∀ j ∈ a.s, 1 ≤ j) :
    ∃ n : ℕ → ℕ, (∀ j ∈ a.s, n j ≤ (2^j)^b) ∧
      A ⊆ Q + τ.errors + (128*L) • a.X + ∑ j ∈ a.s, n j • (a.F j + a.B j) := by
  obtain ⟨n,hn,h⟩ := trace_forms τ.frozen τ.mpos τ.length τ.offsets hs τ.positive τ.entry
    τ.schedule τ.counts τ.phase τ.levels τ.terminal
  exact ⟨n,fun j hj => (hn j hj).trans (Nat.pow_le_pow_right (by positivity) τ.degree),h⟩

def topLevel (n t : ℕ) := (Nat.log 2 (min t ⌊(n:ℝ)^(0.04:ℝ)⌋₊)).succ

theorem band_lengths (n t j : ℕ) (hn : 0 < n) (ht : 0 < t) (hj : j < topLevel n t) :
    2^j ≤ t ∧ ((2^j:ℕ):ℝ) ≤ (n:ℝ)^(0.04:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 1 ≤ ⌊(n:ℝ)^(0.04:ℝ)⌋₊ := Nat.le_floor (by
    push_cast
    exact one_le_rpow hn' (by norm_num))
  have hpow := (Nat.pow_le_pow_right (n:=2) (by decide)
    (Nat.le_of_lt_succ hj)).trans (Nat.pow_log_le_self _ (by omega))
  exact ⟨le_trans hpow (min_le_left _ _),(Nat.cast_le.mpr
    (hpow.trans (min_le_right _ _))).trans (Nat.floor_le (by positivity))⟩

theorem degree_levels (d : First A) (hn : 0 < A.card) (hs : AtScale A (K A.card) t)
    (i : d.p.S) (hi : i ∈ d.I) (u : d.p.S) :
    (partners d.I d.T i u).card*t < 2^(topLevel A.card t)*(K A.card)^2 := by
  have hn' : 0 < (A.card:ℝ) := Nat.cast_pos.mpr hn
  have hk := K_pos hn
  have he := Nat.lt_pow_succ_log_self (b:=2) (by decide) (min t ⌊(A.card:ℝ)^(0.04:ℝ)⌋₊)
  change min _ _ < 2^(topLevel A.card t) at he
  rcases min_lt_iff.mp he with h|h
  · have hb : (partners d.I d.T i u).card ≤ (K A.card)^2 := by
      apply le_trans _ (card_le_K_sq _)
      apply le_trans _ (card_le_card d.p.sub)
      rw [← Fintype.card_coe d.p.S]
      exact card_le_univ (partners d.I d.T i u)
    rw [Nat.mul_comm (partners d.I d.T i u).card]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left t hb) (Nat.mul_lt_mul_of_pos_right h (by positivity))
  · have hd : ((partners d.I d.T i u).card : ℝ) < (A.card:ℝ)^(0.54:ℝ) :=
      Nat.lt_ceil.mp (d.degree i hi u)
    have hh : (A.card:ℝ)^(0.04:ℝ) < ((2^(topLevel A.card t):ℕ):ℝ) :=
      (Nat.floor_lt (by positivity)).mp h
    have hK : √(A.card:ℝ) ≤ K A.card := Nat.le_ceil _
    have hsmall : (partners d.I d.T i u).card < 2^(topLevel A.card t)*K A.card := by
      have heq : (A.card:ℝ)^(0.54:ℝ) = (A.card:ℝ)^(0.04:ℝ)*√(A.card:ℝ) := by
        rw [sqrt_eq_rpow,← rpow_add hn']
        norm_num
      rw [heq] at hd
      exact_mod_cast hd.trans_le (mul_le_mul hh.le hK (sqrt_nonneg _) (by positivity))
    rw [sq,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hs.2.1)
      (Nat.mul_lt_mul_of_pos_right hsmall hk)

def density (k t : ℕ) : ℝ := (k:ℝ)^2 / t

/-- Either there are few exceptional blocks, or there is a partition
with the primary weights and the estimate on every residual input. -/
def PrimaryStage (d : First A) (J t : ℕ) : Prop :=
  d.p.S.card ≤ 3*roundCut A.card ∨
    (roundCut A.card < d.I.card ∧ d.p.S.card ≤ 3*d.I.card ∧
    ∃ (color : d.p.S → ℕ) (V : ℕ → Finset (Finset d.p.S)),
      (∀ j ∈ Ico J (topLevel A.card t), Grouping.Blocks Subtype.val (original d t j)
        (Grouping.colorClass d.I color j)
        (Grouping.pieceSize d.I.card (density (K A.card) t) j) (V j)) ∧
      (∑ j ∈ Ico J (topLevel A.card t), ((V j).card:ℝ) / ((2:ℝ)^j)^3) ≤
        49 * density (K A.card) t ∧
      Grouping.Residue d.I (d.I.filter fun i => color i ∉ Ico J (topLevel A.card t))
        d.T (K A.card) t J)

theorem first_groups (d : First A) (hn : 0 < A.card) (hs : AtScale A (K A.card) t) (J : ℕ) :
    PrimaryStage d J t := by
  have hu : K A.card ≤ roundCut A.card := by
    unfold K roundCut
    apply Nat.ceil_mono
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  rcases d.sizes (card_le_K_sq _) (K_pos hn) hu with ⟨_,h⟩|⟨hi,hm⟩
  · exact .inl h
  have hk := K_pos hn
  have ht : 0 < t := hs.1
  have hd : 0 < density (K A.card) t := by unfold density; positivity
  have he : density (K A.card) t * t = (K A.card:ℝ)^2 :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨f,V,hV,hb,hr⟩ := Grouping.primary_groups Subtype.val (by omega : 0 < d.I.card)
    hk ht hd he (by simpa using hm : Fintype.card d.p.S ≤ 3*d.I.card)
    (degree_levels d hn hs) J
  exact .inr ⟨hi,hm,f,V,hV,hb,Grouping.residue_of_colors hr⟩
