import Green27.Tables
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Counting the two lists of signed marks, including the contribution
of all dyadic levels. -/

open Finset Real Filter
open scoped Pointwise
universe u
noncomputable section
namespace Green27
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem mark_count (B : Finset G) (v : ℕ) :
    E B v ≤ B.card * log ((B.card+v+1:ℕ):ℝ) := by
  have h : (v • B).card ≤ (B.card+v+1)^B.card := by
    calc
      _ ≤ _ := card_iterated_le B v
      _ ≤ (B.card+v).choose v := Nat.choose_le_choose _ (Nat.sub_le _ _)
      _ = (B.card+v).choose B.card := Nat.choose_symm_add.symm
      _ ≤ _ := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  unfold E
  by_cases hv : (v • B).card = 0
  · rw [hv,Nat.cast_zero,log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have he := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow,log_pow] at he
  exact he

theorem marks_bound {R P Q : Finset G} {a b : ℕ} (h : R ⊆ a • P + b • Q) (v : ℕ) :
    E R v ≤ P.card * log ((P.card+a*v+1:ℕ):ℝ) + Q.card * log ((Q.card+b*v+1:ℕ):ℝ) := by
  have hs := nsmul_subset_nsmul_left (n:=v) h
  rw [nsmul_add,← mul_nsmul,← mul_nsmul] at hs
  exact (log_mono hs).trans ((log_add _ _).trans (add_le_add (mark_count _ _) (mark_count _ _)))

/-- Both signs and zero are included in the two alphabets. The logarithmic
bounds include the length v of the longest sum of errors. -/
structure MarkData (R : Finset G) (v n : ℕ) (C : ℝ) where
  P : Finset G
  Q : Finset G
  a : ℕ
  b : ℕ
  forms : R ⊆ a • P + b • Q
  first : (P.card : ℝ) ≤ C * (n:ℝ)^(0.46:ℝ)
  second : (Q.card : ℝ) ≤ C * (n:ℝ)^(0.49:ℝ)
  first_log : log ((P.card+a*v+1:ℕ):ℝ) ≤ C * (n:ℝ)^(0.03:ℝ)
  second_log : log ((Q.card+b*v+1:ℕ):ℝ) ≤ C * log n

theorem MarkData.bound {n v : ℕ} {R : Finset G} {C : ℝ}
    (d : MarkData R v n C) (hc : 0 < C) (hl : 1 ≤ log n) :
    E R v ≤ 2*C^2 * (n:ℝ)^(0.49:ℝ) * log n := by
  have h₁ := mul_le_mul d.first d.first_log (log_natCast_nonneg _) (by positivity)
  have h₂ := mul_le_mul d.second d.second_log (log_natCast_nonneg _) (by positivity)
  rw [mul_mul_mul_comm, ← Real.rpow_add (show (0:ℝ) < n by
    by_contra! hn
    have h0 := le_antisymm hn (Nat.cast_nonneg _)
    rw [h0, log_zero] at hl
    norm_num at hl),show (0.46:ℝ)+0.03 = 0.49 by norm_num] at h₁
  refine (marks_bound d.forms v).trans ((add_le_add h₁ h₂).trans ?_)
  nlinarith only [le_mul_of_one_le_right
    (show (0:ℝ) ≤ C*C * (n:ℝ)^(0.49:ℝ) by positivity) hl]

private theorem log_fourth {B : ℝ} (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, B * (n:ℝ)^(0.49:ℝ) * (log n)^4 ≤ √(n:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) (show (0:ℝ) < 0.01 by norm_num)).bound
    (inv_pos.mpr hB)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop (0:ℕ)] with n hn hp
  have hp' : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  change ‖log (n:ℝ) ^ ((4:ℕ):ℝ)‖ ≤ B⁻¹ * ‖(n:ℝ)^(0.01:ℝ)‖ at hn
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hn
  calc
    _ ≤ B * (n:ℝ)^(0.49:ℝ) * (B⁻¹ * (n:ℝ)^(0.01:ℝ)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = (n:ℝ)^(0.49:ℝ) * (n:ℝ)^(0.01:ℝ) := by field_simp
    _ = _ := by rw [← Real.rpow_add hp',Real.sqrt_eq_rpow]; norm_num

/-- A logarithmic number of applications of the mark bound costs at
most t for all sufficiently large sets, uniformly over the group. -/
theorem marks_at_scale {C : ℝ} (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {Γ : Type u} [AddCommGroup Γ] [DecidableEq Γ],
      ∀ (t v : ℕ) (s : Finset ℕ) (R : Finset Γ),
      1 ≤ t → (K n : ℝ)/t ≤ (log n)^2 → (s.card:ℝ)+1 ≤ C*log n →
      MarkData R v n C → ((s.card:ℝ)+1)*E R v ≤ t := by
  have he := log_fourth (show (0:ℝ) < 2*C^3 by positivity)
  have hl := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and hl)
  refine ⟨N,?_⟩
  intro n hn Γ _ _ t v s R ht hratio hs d
  obtain ⟨h,hl'⟩ := hN n hn
  change 1 ≤ log n at hl'
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t from ht)
  have hr := (Nat.le_ceil (√(n:ℝ))).trans ((div_le_iff₀ ht').mp hratio)
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le hl') 2)
  calc
    _ ≤ (C*log n) * (2*C^2*(n:ℝ)^(0.49:ℝ)*log n) * (log n)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hs (d.bound hc hl') (log_natCast_nonneg _)
        (mul_nonneg hc.le (log_natCast_nonneg _))) (sq_nonneg _)
    _ = 2*C^3*(n:ℝ)^(0.49:ℝ)*(log n)^4 := by ring
    _ ≤ _ := h.trans (hr.trans_eq (mul_comm _ _))

end Green27
