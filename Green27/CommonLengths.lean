import Green27.Stage

/-! Common lengths for the direct and entropy cases. -/
open Finset Real
open scoped Pointwise
universe u
noncomputable section
namespace Green27
open Elimination Preparation Walk Grouping

def extraTerms (J t : ℕ) := (2^J)^finalDegree*t

theorem extra_monotone {J t i : ℕ} (hi : J ≤ i) :
    extraTerms J t ≤ (2^i)^finalDegree*t :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hi) _)

theorem extra_lower {J : ℕ} (hj : 13 ≤ J) (t : ℕ) :
    8*(8192*t) ≤ extraTerms J t ∧ 8*((2^J)^directDegree 1*t) ≤ extraTerms J t := by
  have hw : 2 ≤ 2^J := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 1 ≤ J)
  have hd : directDegree 1 + 17 ≤ finalDegree := Nat.le_add_left _ _
  have he : 2^17 ≤ (2^J)^17 := Nat.pow_le_pow_left hw 17
  have hpos : 0 < 2^J := by omega
  constructor
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((show 8*8192 ≤ 2^17 by decide).trans
      (he.trans (Nat.pow_le_pow_right hpos ((Nat.le_add_left _ _).trans hd))))
  · rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    refine le_trans ?_ (Nat.pow_le_pow_right hpos hd)
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (le_trans (by decide : 8 ≤ 2^17) he)

theorem extra_le_errors {J t : ℕ} {s : Finset ℕ} (hs : J ∈ s) :
    extraTerms J t ≤ errorLength s finalDegree t := by
  have h := Nat.pow_le_pow_right (show 0 < 2^J by positivity)
    (TableData.deg_le finalDegree)
  refine (Nat.mul_le_mul_right t h).trans ?_
  exact le_trans (single_le_sum (f:=fun i => (2^i)^(mixedDegree finalDegree)*t)
    (fun i _ => Nat.zero_le _) hs) ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))

theorem all_lengths {J t : ℕ} {s : Finset ℕ} (hj : 13 ≤ J) (hs : J ∈ s) :
    8192*t ≤ errorLength s finalDegree t ∧
    2*((2^J)^directDegree 1*t)+8192*t ≤ errorLength s finalDegree t := by
  obtain ⟨h1,h2⟩ := extra_lower hj t
  have he := extra_le_errors (t:=t) hs
  omega

variable {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A Q : Finset G} {t J : ℕ} {C : ℝ} {d : First A}

def ErrorBound (n : ℕ) (C : ℝ) : Prop :=
  ∀ {Γ : Type u} [AddCommGroup Γ] [DecidableEq Γ], ∀ (t v : ℕ) (s : Finset ℕ) (R : Finset Γ),
    1 ≤ t → (K n : ℝ)/t ≤ (log n)^2 → (s.card:ℝ)+1 ≤ markConstant C finalDegree*log n →
    MarkData R v n (markConstant C finalDegree) → ((s.card:ℝ)+1)*E R v ≤ t

theorem early_cost {T : Finset G} {hT : 0 ∈ T} {s : Grouping.Stage d t J}
    {τ : Trace A (s.alpha T hT) Q finalDegree 64}
    (h : LaterMarks d τ C) (reg : Regime A.card t J) (hC : markAllowance ≤ C)
    (hj : 13 ≤ J) (hc : ErrorBound.{u} A.card C) :
    ∀ v ≤ 8192*t, E (early d) v ≤ t := by
  let S := Ico J (topLevel A.card t)
  have hJ : J ∈ S := mem_Ico.mpr ⟨le_rfl,reg.j_lt⟩
  have h4 : 4 ≤ A.card := by have := reg.n_large; omega
  have hc' := allowance_le hC
  have hM : 4 ≤ markConstant C finalDegree := by
    unfold markConstant
    linarith [Nat.cast_nonneg (α:=ℝ) (markExponent C finalDegree)]
  have hcount := level_count (J:=J) h4 reg.tpos hM
  have he := h.estimate hc' h4 reg.length (fun j hm =>
    (band_lengths _ _ _ reg.positive reg.tpos (mem_Ico.mp hm).2).1)
  have hm := hc _ _ _ _ reg.tpos reg.ratio hcount he
  intro v hv
  have h0 : 0 ∈ τ.errors := h.row_errors (early_zero d)
  have hu := log_mono (nsmul_subset_nsmul h.row_errors h0 (hv.trans (all_lengths hj hJ).1))
  exact hu.trans ((le_mul_of_one_le_left (log_natCast_nonneg _) (by simp : (1:ℝ) ≤ S.card+1)).trans hm)

end Green27
