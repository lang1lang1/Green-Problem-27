import Green27.Connection

/-! Polynomial lengths after preparation and substitution. -/
open Finset Real
open scoped Pointwise
noncomputable section
namespace Green27
open Elimination Preparation Walk

def lengthExponent (b : ℕ) := mixedDegree b + errorDegree b + 4

lemma K_le_self (n : ℕ) : K n ≤ n := by
  unfold K
  apply Nat.ceil_le.mpr
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  exact_mod_cast (show n ≤ n^2 by nlinarith)

theorem error_polynomial {s : Finset ℕ} {n t : ℕ} (b : ℕ) (hn : 4 ≤ n)
    (ht : t ≤ K n) (hs : ∀ j ∈ s, 2^j ≤ t) :
    errorLength s b t ≤ n^(lengthExponent b) := by
  have ht' := ht.trans (K_le_self n)
  have hcard : s.card ≤ n := by
    rw [← card_range n]
    exact card_le_card (fun i hi => mem_range.mpr
      (Nat.lt_two_pow_self.trans_le ((hs i hi).trans ht')))
  let m := mixedDegree b + errorDegree b
  have hu (v : ℕ) (hv : v ≤ m) : (∑ j ∈ s, (2^j)^v*t) ≤ n^(m+2) := by
    have h := sum_le_card_nsmul s (fun j => (2^j)^v*t) (n^m*n) (fun j hj =>
      Nat.mul_le_mul ((Nat.pow_le_pow_left ((hs j hj).trans ht') _).trans
        (Nat.pow_le_pow_right (by omega) hv)) ht')
    rw [smul_eq_mul] at h
    rw [pow_succ,pow_succ, Nat.mul_comm _ n]
    exact h.trans (Nat.mul_le_mul_right _ hcard)
  have h₁ := hu (mixedDegree b) (Nat.le_add_right _ _)
  have h₂ := hu (errorDegree b) (Nat.le_add_left _ _)
  have h₃ := ht'.trans (Nat.le_self_pow (show m+2 ≠ 0 by omega) n)
  have h₄ := Nat.mul_le_mul_left (n^(m+2)) (show 3 ≤ n^2 by nlinarith)
  change t + _ ≤ n^(m+2+2)
  rw [pow_add _ (m+2) 2]
  omega

lemma positive_copies (m : ℕ) (hm : 1 ≤ m) (p k : ℕ → ℕ) (i : ℕ) :
    0 < copiesUsed m p k i := by
  have : 0 < m := hm
  unfold copiesUsed
  positivity

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A Q : Finset G}
    {a : Alphabet G} {b L t : ℕ} {C : ℝ}

/-- The later marks are individual signed letters. Early errors enter
the alphabet as complete differences of sums of marks. -/
structure LaterMarks (d : First A) (τ : Trace A a Q b L) (C : ℝ) where
  T : Finset G
  zero : 0 ∈ T
  symmetric : -T = T
  letters : a.P = 8 • errors d.p.P d.p.r + T
  ambient : T.card ≤ A.card^2
  count : (T.card:ℝ) ≤ C * (A.card:ℝ)^(0.49:ℝ)
  copies : copiesUsed τ.m τ.p τ.k τ.i ≤ A.card^⌈C⌉₊

namespace LaterMarks
variable {d : First A} {τ : Trace A a Q b L} (h : LaterMarks d τ C)
include h

theorem row_errors : 8 • errors d.p.P d.p.r ⊆ τ.errors := by
  rw [Trace.errors,finalMarks_eq]
  have hz := positive_copies τ.m τ.mpos τ.p τ.k τ.i
  have hs : 8 • errors d.p.P d.p.r ⊆ a.P := by
    rw [h.letters]
    exact fun y hy => by simpa using add_mem_add hy h.zero
  exact (one_nsmul _).symm.le.trans (nsmul_subset_nsmul hs a.hp hz)

theorem neg_errors : -τ.errors = τ.errors := by
  rw [Trace.errors,finalMarks_eq,← neg_nsmul,h.letters,neg_add,← neg_nsmul,
    errors_symm,h.symmetric]

private lemma first_list : a.P ⊆ (16*10^d.p.r) • signed d.p.P + 1 • h.T := by
  have hp : d.p.P - d.p.P ⊆ 2 • signed d.p.P := by
    rw [two_nsmul,sub_eq_add_neg]
    exact add_subset_add (fun _ hy => mem_insert_of_mem (mem_union_left _ hy))
      (fun _ hy => mem_insert_of_mem (mem_union_right _ hy))
  rw [h.letters,one_nsmul]
  apply add_subset_add _ (Subset.refl _)
  have h₁ := nsmul_subset_nsmul_left (n:=8) (nsmul_subset_nsmul_left (n:=10^d.p.r) hp)
  unfold errors
  simp only [← mul_nsmul] at h₁ ⊢
  rw [show 2*10^d.p.r*8 = 16*10^d.p.r by ring] at h₁
  exact h₁

end LaterMarks

def markExponent (C : ℝ) (b : ℕ) := ⌈C⌉₊ + lengthExponent b + 2
def markConstant (C : ℝ) (b : ℕ) := C + 20 + 34 * (markExponent C b + 3:ℝ)

private lemma log_entries {n m r v u i j : ℕ} (hn : 4 ≤ n) (hm : m ≤ n^2)
    (hu : u ≤ n^i) (hv : v ≤ n^j) :
    log ((m + 16*10^r*u*v + 1 : ℕ):ℝ) ≤ (r:ℝ)*log 10 + ((i+j+2+3:ℕ):ℝ)*log n := by
  let x := 10^r*n^(i+j+2)
  have hm' : m ≤ x := hm.trans ((Nat.pow_le_pow_right (by omega : 0 < n)
    (show 2 ≤ i+j+2 by omega)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have he : 16*10^r*u*v ≤ 16*x := by
    unfold x
    rw [mul_assoc (16*10^r),mul_assoc]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul hu hv).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have hx : 0 < x := by unfold x; positivity
  have hpow : 18 ≤ n^3 := (show 18 ≤ 4^3 by decide).trans (Nat.pow_le_pow_left hn _)
  have hle : m + 16*10^r*u*v + 1 ≤ 10^r*n^(i+j+2+3) := by
    rw [pow_add _ (i+j+2),← mul_assoc]
    exact (show _ ≤ x*18 by omega).trans (Nat.mul_le_mul_left _ hpow)
  have hl := log_le_log (by positivity) (Nat.cast_le.mpr hle)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_pow,log_pow] at hl
  norm_num at hl ⊢
  exact hl

private lemma signed_count (P : Finset G) : (signed P).card ≤ P.card + P.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (by rw [card_neg])) _)

namespace LaterMarks
variable {d : First A} {τ : Trace A a Q b L}

def estimate (hc : 4 ≤ C) (hn : 4 ≤ A.card) (ht : t ≤ K A.card)
    (hs : ∀ j ∈ a.s, 2^j ≤ t) (h : LaterMarks d τ C) :
    MarkData τ.errors (errorLength a.s b t) A.card (markConstant C b) := by
  let u := copiesUsed τ.m τ.p τ.k τ.i
  let j := lengthExponent b
  let i := ⌈C⌉₊
  let M := markConstant C b
  have hm : C ≤ M := by unfold M markConstant; linarith [Nat.cast_nonneg (α:=ℝ) (markExponent C b)]
  have hn0 : 0 < A.card := by omega
  have hn' : 0 < (A.card:ℝ) := Nat.cast_pos.mpr hn0
  have hn1 : 1 ≤ (A.card:ℝ) := by exact_mod_cast hn0
  have hv := error_polynomial b hn ht hs
  have hp := signed_count d.p.P
  have hp' := card_le_card d.p.marked
  have hp2 : (signed d.p.P).card ≤ A.card^2 := by nlinarith
  have hr := first_bounds d (card_pos.mp hn0)
  have hflen := log_entries (r:=d.p.r) hn hp2 h.copies hv
  have hslen := log_entries (r:=0) hn h.ambient h.copies hv
  have hcst : ((i+j+2+3:ℕ):ℝ) ≤ M := by
    change ((markExponent C b+3:ℕ):ℝ) ≤ markConstant C b
    unfold markConstant
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (markExponent C b)]
  refine ⟨signed d.p.P,h.T,16*10^d.p.r*u,1*u,
    finalMarks_lists h.first_list (τ.start.state A).stored τ.m τ.p τ.k τ.i,
    ?_,h.count.trans (mul_le_mul_of_nonneg_right hm (by positivity)),?_,?_⟩
  · have hreal := Nat.cast_le (α:=ℝ) |>.mpr hp
    push_cast at hreal
    have h1 := Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 0.46)
    have hl : 11 ≤ M := by unfold M markConstant; linarith [Nat.cast_nonneg (α:=ℝ) (markExponent C b)]
    change _ ≤ M * _
    nlinarith [hr.2]
  · refine hflen.trans ?_
    have h10 : log 10 ≤ 9 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
    have hlog : log A.card ≤ 34*(A.card:ℝ)^(0.03:ℝ) := by
      have h' := log_le_sub_one_of_pos (rpow_pos_of_pos hn' (0.03:ℝ))
      rw [log_rpow hn'] at h'
      linarith [Real.rpow_pos_of_pos hn' (0.03:ℝ)]
    have h1 := mul_le_mul hr.1 h10 (log_nonneg (by norm_num : (1:ℝ) ≤ 10)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (markExponent C b+3))
    change _ + ((markExponent C b+3:ℕ):ℝ)*_ ≤ _
    unfold markConstant
    push_cast at h2 ⊢
    nlinarith only [h1,h2,mul_nonneg (by linarith : 0 ≤ C)
      (Real.rpow_nonneg hn'.le (0.03:ℝ)),Real.rpow_pos_of_pos hn' (0.03:ℝ)]
  · rw [Nat.cast_zero,zero_mul,zero_add] at hslen
    refine le_trans ?_ (hslen.trans (mul_le_mul_of_nonneg_right hcst (log_natCast_nonneg _)))
    apply log_le_log (by positivity)
    apply Nat.cast_le.mpr
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    decide

end LaterMarks
end Green27
