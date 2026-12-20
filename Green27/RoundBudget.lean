import Green27.Parameters
import Green27.Bridge

/-! Numerical estimates for the six phases and the descending levels. -/
open Finset Real
open scoped Pointwise
noncomputable section
namespace Green27
open Elimination

def phaseBase (n : ℕ) : ℝ := 2*root n^4
def freeBound (n : ℕ) : ℝ := root n^254
def entryBound : ℝ := 9 + (8081 + (6 + 2^50 : ℝ))
def height : ℕ := roundsPerLevel entryBound

namespace Regime
variable {n t J : ℕ} (h : Regime n t J)
include h

theorem n_large : 128 ≤ n := by
  have hl := h.large.trans ((le_self_pow₀ h.one (by decide : (400:ℕ) ≠ 0)).trans_eq (root_full n))
  exact_mod_cast hl

lemma log_one : 1 ≤ log n := by
  have h₀ : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by have := h.n_large; omega)
  have h₁ := log_le_log (by norm_num) h₀
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at h₁
  have h₂ := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by norm_num)
  rw [log_inv] at h₂
  push_cast at h₁
  linarith

theorem height_le : (topLevel n t:ℝ) ≤ 4*log n := by
  have h' := level_count (J:=0) (show 4 ≤ n by have := h.n_large; omega) h.tpos
    (show (4:ℝ) ≤ 4 by norm_num)
  rw [Nat.card_Ico, Nat.sub_zero] at h'
  linarith

lemma k_le_d : (K n:ℝ) ≤ density (K n) t := by
  rw [density,le_div_iff₀ (show 0 < (t:ℝ) from Nat.cast_pos.mpr h.tpos),sq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.length) (by positivity)

lemma phase_facts :
    81 ≤ phaseBase n ∧ phaseBase n^50 ≤ (2:ℝ)^50*K n ∧ (roundCut n:ℝ) ≤ phaseBase n^97 := by
  have hx := h.one
  have hm : 1 ≤ root n ^ 388 := one_le_pow₀ hx
  unfold phaseBase
  refine ⟨?_,?_,?_⟩
  · linarith [le_self_pow₀ hx (show (4:ℕ) ≠ 0 by decide),h.large]
  · rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left k_lower (by positivity)
  · rw [mul_pow,← pow_mul]
    change (roundCut n : ℝ) ≤ 2^97 * root n^388
    have he : (roundCut n:ℝ) < root n^388+1 := by
      rw [root_power,show ((388:ℕ):ℝ)/400 = 0.97 by norm_num]
      exact Nat.ceil_lt_add_one (by positivity)
    exact he.le.trans ((show root n^388+1 ≤ 2*root n^388 by linarith).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by decide)) (by positivity)))

theorem free_names {G : Type*} [AddCommGroup G] [DecidableEq G] {A O : Finset G}
    {a : Frame G} {F : ℕ → Finset G} (hF : F 0 ⊆ {0})
    (hc : ∀ j, ((F (j+1)).card:ℝ) ≤ 8081*Elimination.cutoff (density (K n) t) j)
    (ha : ∀ y ∈ A, y ∉ O → a.tag y ≤ topLevel n t ∧ a.q y ∈ F (a.tag y)) :
    (((A \ O).image a.q).card:ℝ) ≤ freeBound n := by
  have hx := h.one
  have hm : (A \ O).image a.q ⊆ insert 0 ((range (topLevel n t)).biUnion fun j => F (j+1)) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := ha y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
    cases he : a.tag y with
    | zero => rw [he] at h₂; exact mem_insert.mpr (.inl (mem_singleton.mp (hF h₂)))
    | succ j =>
      rw [he] at h₂
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),h₂⟩)
  have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hm).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_biUnion_le _)))
  push_cast at hi
  have hf (j : ℕ) (hj : j ∈ range (topLevel n t)) :
      ((F (j+1)).card:ℝ) ≤ 16162 * root n^250 := by
    have hq : ((2:ℝ)^j)^3 ≤ root n^48 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) (h.frequency (mem_range.mp hj)) 3
    refine (hc j).trans ((mul_le_mul_of_nonneg_left (mul_le_mul h.d_upper hq
      (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 8081)).trans ?_)
    rw [mul_assoc (2:ℝ),← pow_add]
    exact le_of_eq (by ring)
  have ht := sum_le_card_nsmul _ (fun j => ((F (j+1)).card:ℝ)) _ hf
  rw [card_range,nsmul_eq_mul] at ht
  have hb := h.height_le.trans (mul_le_mul_of_nonneg_left h.log_le (by norm_num))
  have hh := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 16162*root n^250 by positivity)
  have hn : 64649 ≤ root n ^ 3 :=
    (by norm_num : (64649:ℝ) ≤ 128^3).trans (pow_le_pow_left₀ (by norm_num) h.large _)
  have hlast := mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ root n^251 by positivity)
  rw [← pow_add] at hlast
  unfold freeBound
  rw [show 4*root n*(16162*root n^250) = 64648*root n^251 by
    rw [pow_succ' _ 250]; ring] at hh
  change root n^251 * 64649 ≤ root n^254 at hlast
  linarith only [hi,ht,hh,hlast,one_le_pow₀ (n:=251) hx]

lemma phase_count {p : ℕ → ℕ}
    (hp : ∑ j ∈ range 6, (p j:ℝ) ≤ 6*(1+48*log (phaseBase n)/log (46/45))) :
    ∑ j ∈ range 6, (p j:ℝ) ≤ 14000*log n := by
  have hx := h.one
  have hr : phaseBase n ≤ (n:ℝ) := by
    calc
      _ ≤ root n * root n^4 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
      _ ≤ (n:ℝ) := by rw [← pow_succ']; exact (pow_le_pow_right₀ hx (by decide)).trans_eq (root_full n)
  have hl := log_le_log (by linarith [h.phase_facts.1] : 0 < phaseBase n) hr
  have hlog : 1/46 ≤ log ((46:ℝ)/45) := by
    have h1 := log_le_sub_one_of_pos (x:=((46:ℝ)/45)⁻¹) (by norm_num)
    rw [log_inv] at h1
    linarith
  have hh : 48*log (phaseBase n)/log (46/45) ≤ 2208*log n := by
    apply (div_le_iff₀ (by linarith : 0 < log ((46:ℝ)/45))).mpr
    nlinarith [h.log_one]
  linarith [h.log_one]

lemma copy_count {p k : ℕ → ℕ}
    (hp : ∑ j ∈ range 6, (p j:ℝ) ≤ 6*(1+48*log (phaseBase n)/log (46/45)))
    (hk : ∀ j, k j ≤ height)
    {C : ℝ} (hc : 200000+50*(height:ℝ) ≤ C) :
    copiesUsed 13 p k (topLevel n t) ≤ n^⌈C⌉₊ := by
  let i := topLevel n t
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.positive
  have hu : 0 < (copiesUsed 13 p k i:ℝ) := Nat.cast_pos.mpr (positive_copies _ (by norm_num) _ _ _)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,← log_le_log_iff hu (by positivity),log_pow]
  apply (copiesUsed_log _ (by decide) p k i height (fun j _ => hk j)).trans
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h13 : log 13 ≤ 12 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]
  have hl : (i:ℝ) ≤ 4*log n := h.height_le
  have h1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (i:ℝ)+7 by positivity)
  have h3 := mul_le_mul_of_nonneg_left h13
    (show 0 ≤ (∑ j ∈ range 6,(p j:ℝ)) + (i:ℝ)*height by positivity)
  have h4 := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) height)
  have h5 := mul_le_mul_of_nonneg_right (hc.trans (Nat.le_ceil C)) (log_natCast_nonneg n)
  push_cast
  linarith only [h1,h3,h4,h5,h13,hl,h.phase_count hp,h.log_one,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) height) (log_natCast_nonneg n)]

lemma cost_pool {v : ℕ} (hv : v ≤ 8192*t) :
    (2*(denominator n)^2:ℕ) * log ((2*(denominator n)^2+2*v+1:ℕ):ℝ) ≤ t := by
  have hx := h.one
  have hp : 0 < root n := by linarith
  have hn : 128 ≤ (n:ℝ) := by exact_mod_cast h.n_large
  have hq : ((2*(denominator n)^2:ℕ):ℝ) ≤ 8*root n^120 := by
    push_cast
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.den_bounds.2 2)
      (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [mul_pow,← pow_mul]
    exact le_of_eq (by ring)
  have ha : ((2*(denominator n)^2:ℕ):ℝ) ≤ 8*n := hq.trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hx
      (show (120:ℕ) ≤ 400 by decide)).trans_eq (root_full n)) (by norm_num))
  have hb : (v:ℝ) ≤ 8192*n := by
    exact_mod_cast hv.trans (Nat.mul_le_mul_left 8192 (h.length.trans (K_le_self n)))
  have hh : ((2*(denominator n)^2+2*v+1:ℕ):ℝ) ≤ (n:ℝ)^4 := by
    have hn3 : 16400 ≤ (n:ℝ)^3 :=
      (by norm_num : (16400:ℝ) ≤ 128^3).trans (pow_le_pow_left₀ (by norm_num) hn _)
    have hn4 := mul_le_mul_of_nonneg_right hn3 (Nat.cast_nonneg (α:=ℝ) n)
    rw [← pow_succ] at hn4
    norm_num at hn4
    push_cast at ha ⊢
    linarith
  have hl := log_le_log (by positivity) hh
  rw [log_pow] at hl
  rw [show ((4:ℕ):ℝ) = 4 by norm_num] at hl
  calc
    _ ≤ 8*root n^120*(4*root n) := mul_le_mul hq (by linarith [h.log_le])
      (log_natCast_nonneg _) (by positivity)
    _ = 32*root n^121 := by rw [pow_succ _ 120]; ring
    _ ≤ root n*root n^121 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
    _ ≤ (t:ℝ) := by rw [← pow_succ']; exact (pow_le_pow_right₀ hx (by decide)).trans h.t_lower

theorem elimination_marks {p : ℕ → ℕ}
    (hp : ∑ j ∈ range 6, (p j:ℝ) ≤ 6*(1+48*log (phaseBase n)/log (46/45))) :
    ((∑ j ∈ range 6, (p j:ℝ)) +
      66240*(phaseBase n^49 + (freeBound n + 6*K n)/phaseBase n^25)) +
      ((topLevel n t:ℝ)*height + 22080*(freeBound n + (6+2^50:ℝ)*K n)/√(density (K n) t)) ≤
      (10^23 + 4*(height:ℝ))*(n:ℝ)^(0.49:ℝ) := by
  have hx := h.one
  have hx0 : 0 < root n := by linarith
  have hp1 := (h.phase_count hp).trans (mul_le_mul_of_nonneg_left h.log_le (by norm_num))
  have ht := h.height_le.trans (mul_le_mul_of_nonneg_left h.log_le (by norm_num))
  have he : (n:ℝ)^(0.49:ℝ) = root n ^ 196 := by rw [root_power]; norm_num
  have hk : (K n:ℝ) ≤ 2*root n^254 := h.k_upper.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by norm_num))
  have hpos := show 0 < density (K n) t by linarith [h.d_lower]
  have hd : root n ^ 100 ≤ √(density (K n) t) := by
    apply (le_sqrt (by positivity) hpos.le).mpr
    rw [← pow_mul]
    exact k_lower.trans h.k_le_d
  have hr : root n ^ 100 ≤ phaseBase n^25 := by
    unfold phaseBase
    rw [mul_pow,← pow_mul]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hlow : (freeBound n + 6*K n)/phaseBase n^25 ≤ 13*root n^154 := by
    rw [div_le_iff₀ (by unfold phaseBase; positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
    rw [mul_assoc,← pow_add]
    unfold freeBound
    norm_num
    linarith
  have hhigh : (freeBound n + (6+2^50:ℝ)*K n)/√(density (K n) t) ≤ 10^16*root n^154 := by
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity))
    rw [mul_assoc,← pow_add]
    unfold freeBound
    norm_num
    linarith [show 0 < root n^254 by positivity]
  have hr' : phaseBase n^49 = 2^49 * root n^196 := by rw [phaseBase,mul_pow,← pow_mul]
  have h154 := pow_le_pow_right₀ hx (show (154:ℕ) ≤ 196 by decide)
  have h196 : root n ≤ root n^196 := le_self_pow₀ hx (by decide)
  have hh := mul_le_mul_of_nonneg_right
    (ht.trans (mul_le_mul_of_nonneg_left h196 (by norm_num))) (Nat.cast_nonneg (α:=ℝ) height)
  rw [he,hr',mul_div_assoc (22080:ℝ)]
  linarith only [hhigh,hlow,hp1,hh,h154,h196,hx]

end Regime
end Green27
