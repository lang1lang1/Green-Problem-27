import Green27.EntropyCost
import Green27.GroupingCases

/-! Uniform constants for the dense and common-pool estimates. -/

open Finset Real
open scoped Classical
noncomputable section
namespace Green27.Entropy
namespace Draw

def factor (W k t : ℕ) : ℝ := 20000*W^4*((k:ℝ)/t)^6
def slope (W : ℕ) := 20 + 4*log W
def infoRate (W r : ℕ) := (38 + 5*slope W)*r
def pathRate (W r : ℕ) := (22 + 6*slope W)*r + 7
def sourceCost (W r : ℕ) := 6*r + 2*(infoRate W r + pathRate W r) + 3

variable {W k t d M h r s n : ℕ} {Δ : ℝ}

lemma slope_pos (W : ℕ) : 0 < slope W := by
  have := log_natCast_nonneg W
  unfold slope
  positivity

lemma infoRate_nonneg (W r : ℕ) : 0 ≤ infoRate W r := by
  have := slope_pos W
  unfold infoRate
  positivity

lemma pathRate_lower (W r : ℕ) : 7 ≤ pathRate W r := by
  have := slope_pos W
  unfold pathRate
  exact le_add_of_nonneg_left (by positivity)

lemma factor_log (hw : 1 ≤ W) (ht : 0 < t) (hk : t ≤ k) :
    log (factor W k t) ≤ slope W * (1+log ((k:ℝ)/t)) := by
  have hk' : 0 < k := by omega
  have hz := log_nonneg ((one_le_div (by positivity : (0:ℝ) < t)).mpr
    (Nat.cast_le.mpr hk))
  have hl2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := log_le_log (by norm_num : (0:ℝ) < 20000)
    (by norm_num : (20000:ℝ) ≤ 2^15)
  rw [log_pow] at hl
  unfold factor slope
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast at hl ⊢
  linarith only [mul_nonneg (log_natCast_nonneg W) hz,hl,hl2,hz]

private lemma power_compare {a : ℝ} {i j : ℕ} (hw : 1 ≤ W) (ht : 0 < t)
    (hk : t ≤ k) (hi : i ≤ 4) (hj : j ≤ 6) (ha : a ≤ 20000) :
    a*W^i*((k:ℝ)/t)^j ≤ factor W k t := by
  have hw' : (1:ℝ) ≤ W := by exact_mod_cast hw
  have hz := (one_le_div (by positivity : (0:ℝ) < t)).mpr (Nat.cast_le.mpr hk)
  unfold factor
  gcongr

lemma dense_ratios (hw : 1 ≤ W) (ht : 0 < t) (hk : t ≤ k)
    (hd : 0 < d) (hh : d ≤ 250*h)
    (hr : (M:ℝ)/d ≤ 3*W^2*((k:ℝ)/t)^2)
    (hr₀ : (M:ℝ)/√d ≤ 3*W*k*((k:ℝ)/t))
    (hdg : (M:ℝ)*Δ/d ≤ 60*W^4*k*((k:ℝ)/t)^5) :
    Ratios M d h t (factor W k t) Δ := by
  have hd' : 0 < (d:ℝ) := by positivity
  have hd₂ : (d:ℝ) ≤ 250*h := by exact_mod_cast hh
  have h₂ : 250 ≤ factor W k t := by
    simpa only [pow_zero,mul_one] using power_compare hw ht hk (i := 0) (j := 0)
      (by decide) (by decide) (by norm_num : (250:ℝ) ≤ 20000)
  have hz : (k:ℝ)/t*t = k := div_mul_cancel₀ _ (by positivity)
  let z := (k:ℝ)/t
  change z*t = k at hz
  refine ⟨by linarith,hd₂.trans (by gcongr),?_,?_,?_⟩
  · calc
      _ ≤ 3*W^2*z^2*d := (div_le_iff₀ hd').mp hr
      _ ≤ 3*W^2*z^2*(250*h) := by gcongr
      _ = 750*W^2*z^2*h := by ring
      _ ≤ factor W k t*h := mul_le_mul_of_nonneg_right
        (power_compare hw ht hk (by decide) (by decide) (by norm_num)) (by positivity)
  · calc
      _ ≤ (3*W*k*z*√d)^2 := by
        exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (sqrt_pos.mpr hd')).mp hr₀) _
      _ = 9*W^2*z^4*d*t^2 := by rw [mul_pow,sq_sqrt hd'.le,← hz]; ring
      _ ≤ 9*W^2*z^4*(250*h)*t^2 := by gcongr
      _ = 2250*W^2*z^4*h*t^2 := by ring
      _ ≤ factor W k t*h*t^2 := by
        have hp := power_compare hw ht hk (i := 2) (j := 4) (by decide) (by decide)
          (by norm_num : (2250:ℝ) ≤ 20000)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
          (by positivity)
  · calc
      _ = (M:ℝ)*Δ := mul_comm _ _
      _ ≤ 60*W^4*k*z^5*d := (div_le_iff₀ hd').mp hdg
      _ ≤ 60*W^4*k*z^5*(250*h) := by unfold z; gcongr
      _ = 15000*W^4*z^6*h*t := by rw [← hz]; ring
      _ ≤ factor W k t*h*t := by
        have hp := power_compare hw ht hk (i := 4) (j := 6) (by decide) (by decide)
          (by norm_num : (15000:ℝ) ≤ 20000)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity))
          (by positivity)

lemma information_rate (hw : 1 ≤ W) (ht : 128 ≤ t) (hk : t ≤ k)
    (hm : 0 < M) (hd : 0 < d) (hh : 0 < h) (hΔ : 0 ≤ Δ)
    (hs : t/64 < s) (hlen : s ≤ r*t)
    (hr : Ratios M d h t (factor W k t) Δ) :
    informationCost s M h (t/64) d Δ ≤ infoRate W r*t*(1+log ((k:ℝ)/t)) := by
  have hz := log_nonneg ((one_le_div (by positivity : (0:ℝ) < t)).mpr
    (Nat.cast_le.mpr hk))
  apply (information_bound hm hd hh hr.one hΔ ht hs hr.size hr.root hr.degree).trans
  simpa only [zero_mul,add_zero,infoRate] using linear_cost
    (by norm_num : (0:ℝ) ≤ 38) (by norm_num : (0:ℝ) ≤ 5) (le_refl 0)
    hz (slope_pos W).le (factor_log hw (by omega) hk) hlen

universe u
lemma partner_rate {V G : Type u} [Fintype V] [Nonempty V]
    [AddCommGroup G] [DecidableEq G] (E : V → V → Prop) (F : Finset G) (hF : F.Nonempty)
    (hw : 1 ≤ W) (ht : 128 ≤ t) (hk : t ≤ k)
    (hm : 0 < M) (hh : 0 < h) (hΔ : 0 ≤ Δ) (hs : t/64 < n+1)
    (hn : n+1 ≤ Fintype.card V) (hlen : n+1 ≤ r*t)
    (hr : Ratios M (Fintype.card V) h t (factor W k t) Δ)
    (hlog : log (Fintype.card V) ≤ t) (he : Green27.E F n ≤ t) :
    pathCost E F n h M Δ ≤ pathRate W r*t*(1+log ((k:ℝ)/t)) := by
  have hz := log_nonneg ((one_le_div (by positivity : (0:ℝ) < t)).mpr
    (Nat.cast_le.mpr hk))
  apply (path_bound E F hF hm hh hr.one hΔ ht hs hn hr.size hr.alphabet
    hr.root hr.degree hlog he).trans
  exact linear_cost (by norm_num) (by norm_num) (by norm_num)
    hz (slope_pos W).le (factor_log hw (by omega) hk) (Nat.le_of_succ_le hlen)

end Draw

end Green27.Entropy
