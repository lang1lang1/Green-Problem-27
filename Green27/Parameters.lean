import Green27.Connection
import Green27.GroupingSample

/-! Explicit estimates for the scales and the number of sampled marks.
Write n as x^400, so that all powers in Sections 5–6 have integral exponents. -/
open Finset Real Filter
open scoped Pointwise
noncomputable section
namespace Green27

def root (n : ℕ) := (n:ℝ)^(1/400:ℝ)

lemma root_power (n m : ℕ) : (root n)^m = (n:ℝ)^((m:ℝ)/400) := by
  rw [root,← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

lemma root_full (n : ℕ) : (root n)^400 = n := by rw [root_power]; norm_num

lemma root_half (n : ℕ) : (root n)^200 = √(n:ℝ) := by
  rw [root_power,Real.sqrt_eq_rpow]
  norm_num

structure Regime (n t J : ℕ) : Prop where
  large : 128 ≤ root n
  cutoff : ((2^J:ℕ):ℝ) ≤ root n
  log_le : log n ≤ root n
  tpos : 1 ≤ t
  length : t ≤ K n
  ratio : (K n:ℝ)/t ≤ (log n)^2

theorem regime_eventually (J : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t, 1 ≤ t → t ≤ K n →
      (K n:ℝ)/t ≤ (log n)^2 → Regime n t J := by
  have hr : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/400)).comp tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/400)).bound one_pos
  apply eventually_atTop.mp
  filter_upwards [hr.eventually_ge_atTop 128,hr.eventually_ge_atTop ((2^J:ℕ):ℝ),
    tendsto_natCast_atTop_atTop.eventually hl] with n h1 h2 h3
  change ‖log (n:ℝ)‖ ≤ 1 * ‖root n‖ at h3
  rw [Real.norm_of_nonneg (log_natCast_nonneg _),one_mul,Real.norm_of_nonneg (by linarith)] at h3
  exact fun _ ht hk h => ⟨h1,h2,h3,ht,hk,h⟩

namespace Regime
variable {n t J : ℕ} (h : Regime n t J)
include h

lemma one : 1 ≤ root n := by linarith [h.large]

omit h in
lemma k_lower : root n ^ 200 ≤ K n := by rw [root_half]; exact Nat.le_ceil _

lemma positive : 0 < n := by
  have hp : 0 < root n := zero_lt_one.trans_le h.one
  have : 0 < (n:ℝ) := (show 0 < root n ^ 400 by positivity).trans_eq (root_full n)
  exact_mod_cast this

lemma k_upper : (K n:ℝ) ≤ 2*root n^200 := by rw [root_half]; exact K_le h.positive

omit h in
lemma u_lower : root n ^ 388 ≤ roundCut n := by
  rw [root_power,show ((388:ℕ):ℝ)/400 = 0.97 by norm_num]
  exact Nat.le_ceil _

lemma t_lower : root n ^ 198 ≤ t := by
  have ht : (0:ℝ) < t := Nat.cast_pos.mpr h.tpos
  have hr := (div_le_iff₀ ht).mp (h.ratio.trans (pow_le_pow_left₀ (log_natCast_nonneg _) h.log_le 2))
  have he := (k_lower (n:=n)).trans hr
  rw [show (200:ℕ) = 2+198 by rfl,pow_add] at he
  exact le_of_mul_le_mul_left he (pow_pos (zero_lt_one.trans_le h.one) _)

lemma t_large : 128 ≤ t := by
  have hl := h.large.trans ((le_self_pow₀ h.one (by decide : (198:ℕ) ≠ 0)).trans h.t_lower)
  exact_mod_cast hl

lemma u_large : 20 ≤ roundCut n := by
  have hl := h.large.trans ((le_self_pow₀ h.one (by decide : (388:ℕ) ≠ 0)).trans (u_lower (n:=n)))
  have hu : 128 ≤ roundCut n := by exact_mod_cast hl
  omega

lemma d_lower : 1 ≤ density (K n) t := by
  have ht : (0:ℝ) < t := Nat.cast_pos.mpr h.tpos
  have hk : (t:ℝ) ≤ K n := Nat.cast_le.mpr h.length
  exact (one_le_div ht).mpr (hk.trans (le_self_pow₀ (by exact_mod_cast h.tpos.trans h.length)
    (by decide : (2:ℕ) ≠ 0)))

lemma d_upper : density (K n) t ≤ 2 * root n^202 := by
  have hr := h.ratio.trans (pow_le_pow_left₀ (log_natCast_nonneg _) h.log_le 2)
  unfold density
  rw [sq,mul_div_assoc,show (202:ℕ) = 200+2 by rfl,pow_add,← mul_assoc]
  exact mul_le_mul h.k_upper hr (by positivity) (by positivity)

lemma j_lt : J < topLevel n t := by
  have ht : 2^J ≤ t := by
    exact_mod_cast h.cutoff.trans ((le_self_pow₀ h.one (by decide : (198:ℕ) ≠ 0)).trans h.t_lower)
  have hq : 2^J ≤ ⌊(n:ℝ)^(0.04:ℝ)⌋₊ := by
    apply Nat.le_floor
    refine h.cutoff.trans ((le_self_pow₀ h.one (by decide : (16:ℕ) ≠ 0)).trans ?_)
    rw [root_power,show ((16:ℕ):ℝ)/400 = 0.04 by norm_num]
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (le_min ht hq))

lemma frequency {j : ℕ} (hj : j < topLevel n t) : (2:ℝ)^j ≤ root n ^ 16 := by
  have h' := (band_lengths n t j h.positive h.tpos hj).2
  rw [root_power,show ((16:ℕ):ℝ)/400 = 0.04 by norm_num]
  simpa using h'

lemma group_sizes {j : ℕ} (hj : j < topLevel n t) :
    density (K n) t * ((2:ℝ)^j)^3 ≤ roundCut n ∧
    n * (2^j)^3 ≤ 3*(t*roundCut n) := by
  have hq : ((2:ℝ)^j)^3 ≤ root n^48 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) (h.frequency hj) 3
  have hx := h.one
  constructor
  · calc
      _ ≤ (2*root n^202)*root n^48 := mul_le_mul h.d_upper hq (by positivity) (by positivity)
      _ = 2*root n^250 := by rw [mul_assoc,← pow_add]
      _ ≤ root n * root n^250 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact (pow_le_pow_right₀ hx (by decide)).trans (u_lower (n:=n))
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    calc
      _ ≤ root n^400 * root n^48 := mul_le_mul (root_full _).ge hq (by positivity) (by positivity)
      _ ≤ root n^198 * root n^388 := by rw [← pow_add,← pow_add]; exact pow_le_pow_right₀ hx (by decide)
      _ ≤ (t:ℝ)*roundCut n := mul_le_mul h.t_lower (u_lower (n:=n)) (by positivity) (by positivity)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

lemma sampled_count {p : ℕ} (hp : (p:ℝ) ≤
    49 * density (K n) t * ((2:ℝ)^(topLevel n t - 1))^3) :
    (p:ℝ) ≤ root n ^ 251 := by
  have hj : topLevel n t - 1 < topLevel n t := by have := h.j_lt; omega
  have hq : ((2:ℝ)^(topLevel n t - 1))^3 ≤ root n^48 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) (h.frequency hj) 3
  have hx := h.one
  calc
    _ ≤ _ := hp
    _ ≤ 49 * (2*root n^202)*root n^48 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h.d_upper (by norm_num)) hq (by positivity) (by positivity)
    _ = 98*root n^250 := by rw [mul_assoc,mul_assoc (2:ℝ),← pow_add]; ring
    _ ≤ _ := by
      rw [pow_succ' _ 250]
      exact mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)

omit h in
def denominator (n : ℕ) := ⌈root n ^ 60⌉₊

lemma den_bounds : root n^60 ≤ denominator n ∧ (denominator n:ℝ) ≤ 2 * root n^60 := by
  have hx := h.one
  exact ⟨Nat.le_ceil _,by
    have hb : (denominator n:ℝ) < root n^60+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_pow₀ (n:=60) hx]⟩

lemma den_pos : 0 < denominator n :=
  Nat.cast_pos (α:=ℝ) |>.mp ((pow_pos (zero_lt_one.trans_le h.one) _).trans_le h.den_bounds.1)

lemma sampling_size : K n * (denominator n)^3 ≤ roundCut n := by
  have hx := h.one
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ 2*root n^200*(2*root n^60)^3 :=
      mul_le_mul h.k_upper (pow_le_pow_left₀ (by positivity) h.den_bounds.2 _) (by positivity) (by positivity)
    _ = 16*root n^380 := by
      rw [mul_pow,← pow_mul,show (380:ℕ)=200+60*3 by rfl,pow_add]
      ring
    _ ≤ root n * root n^380 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
    _ ≤ _ := by rw [← pow_succ']; exact (pow_le_pow_right₀ hx (by decide)).trans u_lower

lemma log_bound {a p : ℕ} (ha : a ≤ n) (hp : p ≤ n) :
    log (2*(a:ℝ)*(p+1)+2) ≤ 3*root n := by
  have hx := h.one
  have hn : 128 ≤ (n:ℝ) := h.large.trans ((le_self_pow₀ hx (by decide : (400:ℕ) ≠ 0)).trans_eq
    (root_full n))
  have he : 2*(a:ℝ)*(p+1)+2 ≤ (n:ℝ)^3 := by
    calc
      _ ≤ 2*(n:ℝ)*(n+1)+2 := by gcongr
      _ ≤ 6*(n:ℝ)^2 := by nlinarith
      _ ≤ _ := by
        rw [pow_succ',pow_succ' _ 2]
        nlinarith [mul_nonneg (show (0:ℝ) ≤ n-6 by linarith) (sq_nonneg (n:ℝ))]
  have hl := log_le_log (by positivity) he
  rw [log_pow] at hl
  push_cast at hl
  linarith [h.log_le]

theorem sampled_budget {a p : ℕ} (ha : a ≤ n) (hp : (p:ℝ) ≤
    49*density (K n) t * ((2:ℝ)^(topLevel n t-1))^3) :
    Grouping.markBudget a p (denominator n) ≤ (n:ℝ)^(0.49:ℝ) := by
  have hx := h.one
  have hz : 0 < (denominator n:ℝ) := Nat.cast_pos.mpr h.den_pos
  have hp' := h.sampled_count hp
  have hpn : p ≤ n := Nat.cast_le (α:=ℝ) |>.mp
    (hp'.trans ((pow_le_pow_right₀ hx (show (251:ℕ) ≤ 400 by decide)).trans_eq (root_full n)))
  have hratio : (denominator n:ℝ)⁻¹*p ≤ root n^191 := by
    rw [inv_mul_le_iff₀ hz]
    rw [show (251:ℕ) = 60+191 by rfl,pow_add] at hp'
    exact hp'.trans (mul_le_mul_of_nonneg_right h.den_bounds.1 (by positivity))
  have hscale : 4*(481*log (2*(a:ℝ)*(p+1)+2)+1) ≤ root n^3 := by
    have h1 : (5800:ℝ) ≤ root n^2 := by
      exact (by norm_num : (5800:ℝ) ≤ 128^2).trans (pow_le_pow_left₀ (by norm_num) h.large _)
    have hh := mul_le_mul_of_nonneg_right h1 (show 0 ≤ root n by linarith)
    rw [pow_succ _ 2]
    linarith [h.log_bound ha hpn]
  unfold Grouping.markBudget
  calc
    _ ≤ root n^3*root n^191 := mul_le_mul hscale hratio (by positivity) (by positivity)
    _ ≤ root n^196 := by rw [← pow_add]; exact pow_le_pow_right₀ hx (by decide)
    _ = _ := by rw [root_power]; norm_num

end Regime
end Green27
