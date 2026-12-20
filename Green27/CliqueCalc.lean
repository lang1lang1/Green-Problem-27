import Green27.CliqueDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Real inequalities for the weighted clique estimate in Section 8. -/
noncomputable section
namespace Green27.Clique
open Set Real
variable {b L M : ℕ}

private def rad (b : ℕ) (x : ℝ) := √((alpha b / 2)^2 + 2*x)
private def curve (b : ℕ) (x : ℝ) := (b : ℝ) ^ (rad b x - alpha b / 2)
private def start (b : ℕ) : ℝ := if b = 2 then 1 else 0

private lemma alpha_pos (b : ℕ) : 0 < alpha b := by
  unfold alpha
  split <;> norm_num

private lemma start_nn (b : ℕ) : 0 ≤ start b := by
  unfold start
  split <;> norm_num

private lemma rad_pos (b : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < rad b x := by
  have := alpha_pos b
  unfold rad
  positivity

private lemma rad_mono (b : ℕ) : Monotone (rad b) := by
  intro x y h
  exact Real.sqrt_le_sqrt (by linarith)

theorem inv_nonneg (b L : ℕ) : 0 ≤ inv b L := by
  have := alpha_pos b
  unfold inv
  apply sub_nonneg.mpr
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)

theorem quad_inv (b L : ℕ) : quad b (inv b L) = L := by
  unfold quad inv
  have h := Real.sq_sqrt (show 0 ≤ (alpha b / 2)^2 + 2 * (L:ℝ) by positivity)
  nlinarith

private lemma eval (b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    curve b (quad b x) = (b:ℝ) ^ x := by
  have := alpha_pos b
  unfold curve rad quad
  rw [show (alpha b / 2)^2 + 2 * (x * (x + alpha b) / 2) =
    (x + alpha b / 2)^2 by ring, Real.sqrt_sq (by positivity), add_sub_cancel_right]

private lemma curve_mono (hb : 2 ≤ b) : Monotone (curve b) := by
  intro x y he
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega))
    (by have := rad_mono b he; linarith)

private lemma curve_deriv (hb : 2 ≤ b) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (curve b) (log b * (curve b x / rad b x)) x := by
  have := alpha_pos b
  have hp : 0 < (b:ℝ) := by positivity
  have hd : HasDerivAt (fun t : ℝ => (alpha b / 2)^2 + 2*t) 2 x := by
    simpa using (((hasDerivAt_id' x).const_mul 2).const_add ((alpha b / 2)^2))
  have hr := (hd.sqrt (by dsimp; positivity)).sub_const (alpha b / 2)
  have hc := hr.const_rpow hp
  convert hc using 1 <;> first | rfl | (unfold curve rad; ring)

private lemma rad_log (hb : 2 ≤ b) {x : ℝ} (hx : start b ≤ x) :
    1 ≤ log b * rad b x := by
  have hs : 3/2 ≤ rad b x := by
    unfold rad
    apply (Real.le_sqrt (by norm_num) (by have := (start_nn b).trans hx; positivity)).mpr
    unfold start at hx
    unfold alpha
    split <;> split at hx <;> first | contradiction | linarith
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ b by exact_mod_cast hb)
  nlinarith [Real.log_two_gt_d9]

private theorem curve_convex (hb : 2 ≤ b) : ConvexOn ℝ (Ici (start b)) (curve b) := by
  have hp : 0 < (b:ℝ) := by positivity
  have hl : 0 < log b := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hs : ∀ {x : ℝ}, x ∈ Ici (start b) → 0 ≤ x :=
    fun {_} h => (start_nn b).trans h
  apply MonotoneOn.convexOn_of_deriv (convex_Ici _)
  · exact fun _ h => (curve_deriv hb (hs h)).continuousAt.continuousWithinAt
  · exact fun _ h => (curve_deriv hb (hs (interior_subset h))).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  have hxp := hs (interior_subset hx)
  have hyp := hs (interior_subset hy)
  rw [(curve_deriv hb hxp).deriv,(curve_deriv hb hyp).deriv]
  apply mul_le_mul_of_nonneg_left _ hl.le
  rw [div_le_div_iff₀ (rad_pos b hxp) (rad_pos b hyp)]
  have hrad := rad_log hb (show start b ≤ x from interior_subset hx)
  have he : rad b y ≤ (b:ℝ) ^ (rad b y - rad b x) * rad b x := by
    rw [Real.rpow_def_of_pos hp]
    have ht := mul_le_mul_of_nonneg_right hrad (sub_nonneg.mpr (rad_mono b hxy))
    have hlb := Real.add_one_le_exp (log b * (rad b y - rad b x))
    exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_right hlb (rad_pos b hxp).le)
  have hfac : curve b x * (b:ℝ) ^ (rad b y - rad b x) = curve b y := by
    unfold curve
    rw [← Real.rpow_add hp]
    congr 1
    ring
  calc
    _ ≤ curve b x * ((b:ℝ) ^ (rad b y - rad b x) * rad b x) :=
        mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [← mul_assoc, hfac]

theorem bound_base (_hb : 2 ≤ b) :
    bound b (threshold b) = if b = 2 then (4:ℝ) else b := by
  change curve b (threshold b) = _
  by_cases h : b = 2
  · subst b
    rw [show (threshold 2 : ℝ) = quad 2 2 by norm_num [threshold,quad,alpha],
      eval 2 (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  · rw [show (threshold b : ℝ) = quad b 1 by norm_num [threshold,quad,alpha,h],
      eval b (by norm_num : (0:ℝ) ≤ 1),Real.rpow_one,ite_eq_right h]


/-- Ordered pairs of endpoints give ordered secant slopes. -/
private theorem slope_le {x y z w : ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hw : w ∈ s)
    (hxy : x < y) (hzw : z < w) (hxz : x ≤ z) (hyw : y ≤ w) :
    (f y - f x)/(y-x) ≤ (f w-f z)/(w-z) := by
  refine (h.secant_mono hx hy hw hxy.ne' (hxz.trans_lt hzw).ne' hyw).trans ?_
  have e := h.secant_mono hw hx hz (hxz.trans_lt hzw).ne hzw.ne hxz
  convert e using 1 <;> rw [← neg_div_neg_eq, neg_sub, neg_sub]

private theorem baseline (_hb : 2 ≤ b) (hM : threshold b ≤ M) :
    start b ≤ (M:ℝ) := by
  unfold start threshold at *
  split <;> split at hM <;> first | contradiction | norm_cast; omega

private theorem unit_gain (hb : 2 ≤ b) (hM : threshold b ≤ M) (hml : M < L) :
    (L:ℝ) - M ≤ bound b L - bound b M := by
  have hh : start b + 2 = (threshold b : ℝ) := by
    unfold start threshold
    split <;> norm_num
  have hlo : start b < (threshold b : ℝ) := by linarith
  have he : (M:ℝ) < L := by exact_mod_cast hml
  have ha : (threshold b:ℝ) ≤ M := by exact_mod_cast hM
  have hbase : curve b (threshold b) = if b = 2 then (4:ℝ) else b := bound_base hb
  have hs : curve b (start b) = if b = 2 then (2:ℝ) else 1 := by
    by_cases e : b = 2
    · subst b
      rw [show start 2 = quad 2 1 by norm_num [start,quad,alpha],
        eval 2 (by norm_num : (0:ℝ) ≤ 1)]
      norm_num
    · rw [show start b = quad b 0 by simp [start,e,quad],eval b le_rfl]
      simp [e]
  have hone : 1 ≤ (curve b (threshold b) - curve b (start b))/((threshold b:ℝ)-start b) := by
    rw [hbase,hs,le_div_iff₀ (by linarith : 0 < (threshold b:ℝ)-start b)]
    split
    · linarith
    · have : (3:ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
      linarith
  have hl := (hlo.le.trans ha).trans he.le
  have hslope := slope_le (curve_convex hb) (Set.mem_Ici.mpr (le_refl (start b)))
    (show (threshold b:ℝ) ∈ Ici (start b) from hlo.le)
    (show (M:ℝ) ∈ Ici (start b) from hlo.le.trans ha)
    (show (L:ℝ) ∈ Ici (start b) from hl)
    hlo he (hlo.le.trans ha) (ha.trans he.le)
  exact (one_le_div (sub_pos.mpr he)).mp (hone.trans hslope)

theorem isolated_one (hb : 2 ≤ b) (hM : threshold b ≤ M) :
    bound b M + 1 ≤ bound b (M+1) := by
  have hg := unit_gain hb hM (Nat.lt_succ_self M)
  rw [Nat.cast_succ] at hg
  linarith

private lemma increment (hb : 2 ≤ b) (hM : threshold b ≤ M)
    {x y : ℝ} (hs : start b ≤ x) (hxy : x ≤ y) (hy : y ≤ L)
    (hd : (M:ℝ) + (y-x) ≤ L) :
    bound b M + (curve b y - curve b x) ≤ bound b L := by
  change curve b (M:ℝ) + (curve b y - curve b x) ≤ curve b L
  by_cases hmx : M ≤ x
  · linarith [curve_mono hb hmx,curve_mono hb hy]
  have hxm := (not_le.mp hmx).le
  have hm := baseline hb hM
  have hml : (M:ℝ) ≤ L := by linarith
  rcases hxy.eq_or_lt with rfl | hxy
  · simpa using curve_mono hb hml
  have hmL : (M:ℝ) < L := by linarith
  have he := slope_le (curve_convex hb) hs (hs.trans hxy.le) hm (hm.trans hml)
    hxy hmL hxm hy
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hmL)] at he
  have hg := sub_nonneg.mpr (curve_mono hb hml)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hmL)
  nlinarith [mul_nonneg hg (show 0 ≤ (L:ℝ)-M-(y-x) by linarith)]

theorem isolated_two (hb : 3 ≤ b) (hM : threshold b ≤ M) :
    bound b M + ((b:ℝ)-1) ≤ bound b (M+2) := by
  have he : b ≠ 2 := by omega
  have h0 : start b = 0 := by simp [start,he]
  have h1 : quad b 1 = 2 := by norm_num [quad,alpha,he]
  have hq : quad b 0 = 0 := by simp [quad]
  have hin := increment (L:=M+2) (show 2 ≤ b by omega) hM
    (x:=quad b 0) (y:=quad b 1) (by rw [h0,hq]) (by rw [h1,hq]; norm_num)
    (by rw [h1]; push_cast; linarith) (by rw [h1,hq]; push_cast; linarith)
  rwa [eval b le_rfl,eval b (by norm_num : (0:ℝ) ≤ 1),Real.rpow_one,Real.rpow_zero] at hin

private theorem exp_two_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (2:ℝ)^x ≤ 1+x := by
  have h := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (log 2))
    (sub_nonneg.mpr hx') hx (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_comm]
  linarith

/-- The multiplicity contributed by cliques through a deleted vertex. -/
theorem step (hb : 2 ≤ b) (hM : threshold b ≤ M) (_hL : threshold b < L)
    {a D : ℝ} (ha : 0 ≤ a) (_ha1 : a ≤ 1) (hb2 : b = 2 → a = 1)
    (hd : 0 ≤ D) (hu : a + D ≤ inv b L)
    (hc : (M : ℝ) + quad b a + a * D ≤ L) :
    bound b M + ((b:ℝ)^a - 1) * (b:ℝ)^D ≤ bound b L := by
  by_cases hs : start b ≤ quad b D
  · have hq : quad b D ≤ quad b (a+D) := by
      unfold quad
      gcongr <;> first | linarith | have := alpha_pos b; positivity
    have hq' : quad b (a+D) ≤ L := by
      rw [← quad_inv b L]
      unfold quad
      have := alpha_pos b
      gcongr
      exact inv_nonneg b L
    have hi := increment hb hM hs hq hq' (by unfold quad at *; linarith)
    rw [eval b hd,eval b (by linarith : 0 ≤ a + D),Real.rpow_add (by positivity : 0 < (b:ℝ))] at hi
    linarith
  · have he : b = 2 := by
      by_contra hn
      have : 0 ≤ quad b D := by unfold quad; have := alpha_pos b; positivity
      exact hs (by simpa [start,hn])
    subst b
    have e := hb2 rfl
    subst a
    norm_num [start,quad,alpha] at hs hc
    have hml : (M:ℝ) < L := by linarith
    have hg := unit_gain hb hM (show M < L by exact_mod_cast hml)
    have hx : D ≤ 1 := by nlinarith
    norm_num
    linarith [exp_two_le hd hx]

end Green27.Clique
