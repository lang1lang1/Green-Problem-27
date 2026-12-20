import Green27.EntropyDense

/-! Numerical bounds for the two entropy costs. -/

open Finset Real
open scoped Classical Pointwise
noncomputable section
namespace Green27.Entropy
namespace Draw

variable {n s t r k h d M q : ℕ} {γ Δ A : ℝ}

lemma factorial_log {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (n:ℝ) * log a - a ≤ log n.factorial := by
  have hf : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have he := log_le_log (by positivity) (Real.pow_div_factorial_le_exp a ha.le n)
  rw [log_div (by positivity) hf.ne',log_pow,Real.log_exp] at he
  linarith

private lemma weight (m d h γ s t : ℝ) (hd : 0 < d) (hh : 0 < h)
    (hg : 1 ≤ γ) (hs : 0 < s) (ht : 0 < t) (hle : t ≤ 64*s)
    (hr : d ≤ γ*h) (hroot : m^2 ≤ γ*h*t^2) :
    16 * (2 * m)^2 + (1/h)^2 * d * (4 * s * d)^2 ≤
      2^20 * γ^3 * s^2 * h := by
  have hg₀ : 0 < γ := by linarith
  have h₁ : 16 * (2 * m)^2 ≤ 16*4*γ^3*h*(64*s)^2 := by
    rw [show 16 * (2*m)^2 = 16*4*m^2 by ring]
    apply (mul_le_mul_of_nonneg_left hroot (by norm_num : (0:ℝ) ≤ 16*4)).trans
    have he : γ ≤ γ^3 := le_self_pow₀ hg (by decide)
    rw [← mul_assoc,← mul_assoc]
    gcongr
  have h₂ : (1/h)^2 * d * (4*s*d)^2 ≤ 16*γ^3*s^2*h := by
    calc
      _ ≤ (1/h)^2 * (γ*h) * (4*s*(γ*h))^2 := by gcongr
      _ = _ := by field_simp; ring
  linarith only [h₁,h₂,show 0 ≤ γ^3*s^2*h by positivity]

private lemma ratio (m Δ h γ q t : ℝ) (hm : 0 < m) (hh : 0 < h)
    (hg : 1 ≤ γ) (hq : 0 < q) (hle : t ≤ 128*q) (hdeg : Δ*m ≤ γ*h*t) :
    1 + (Δ/h) / (q * m⁻¹) ≤ 2^8 * γ := by
  have hg₀ : 0 < γ := by linarith
  have he : (Δ/h) / (q * m⁻¹) = (Δ*m)/(h*q) := by field_simp
  rw [he]
  have hl : (Δ*m)/(h*q) ≤ 128*γ := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hdeg,mul_le_mul_of_nonneg_left hle (show 0 ≤ γ*h by positivity)]
  linarith

/-- A common ratio γ controls the partner-set size, alphabet and degree.
Only log γ appears in the information budget. -/
theorem information_bound (hm : 0 < M) (hd : 0 < d) (hh : 0 < h)
    (hg : 1 ≤ γ) (hΔ : 0 ≤ Δ) (ht : 128 ≤ t) (hs : t/64 < s)
    (hr : (d:ℝ) ≤ γ*h) (hroot : (M:ℝ)^2 ≤ γ*h*t^2) (hdeg : Δ*M ≤ γ*h*t) :
    informationCost s M h (t/64) d Δ ≤ s * (38 + 5*log γ) := by
  have hg₀ : 0 < γ := by linarith
  have hq : 0 < t/64 := by omega
  have hs₀ : 0 < s := by omega
  have h₁ := weight M d h γ s t (by positivity) (by positivity)
    hg (by positivity) (by positivity) (by exact_mod_cast (show t ≤ 64*s by omega)) hr hroot
  have h₂ := ratio M Δ h γ (t/64:ℕ) t (by positivity) (by positivity) hg
    (by positivity) (by exact_mod_cast (show t ≤ 128*(t/64) by omega)) hdeg
  have h₃ := factorial_log (by positivity : 0 < (2*s:ℝ)) (2*s)
  have hl₁ := log_le_log (by positivity) h₁
  have hl₂ := log_le_log (by positivity) h₂
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at hl₁
  rw [log_mul (by positivity) (by positivity),log_pow] at hl₂
  rw [log_mul (by positivity) (by positivity)] at h₃
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h0 : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold informationCost
  rw [log_mul (by positivity) (by positivity),log_pow]
  push_cast at hl₁ hl₂ h₃
  have hs' : 0 ≤ (s:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hl₁ hs',mul_le_mul_of_nonneg_left hl₂ hs',
    h₃,mul_le_mul_of_nonneg_left hl hs',mul_nonneg hs' h0]

private lemma path_weight (m n e h γ t Δ : ℝ)
    (hm : 0 < m) (hn : 0 < n) (he : 0 ≤ e) (hh : 0 < h) (hg : 1 ≤ γ)
    (ht : 0 < t) (hΔ : 0 ≤ Δ) (hle : t ≤ 128*n)
    (hr : n ≤ γ*h) (hedge : e ≤ (γ*h)^2)
    (halph : m ≤ γ*h) (hroot : m^2 ≤ γ*h*t^2) (hdeg : Δ*m ≤ γ*h*t) :
    m^2 * (16 + 4*n*((1/h)^3*(e*4)) + 8*n*((1/h)^4*(e*(Δ*(4*m)))) +
      4*n^2*((1/h)^5*(e*(4*m)^2))) ≤ 2^20*γ^6*n^2*h := by
  have hg₀ : 0 < γ := by linarith
  have h₁ : m^2 * 16 ≤ 16*128^2*γ^6*n^2*h := by
    calc
      _ ≤ (γ^6*h*(128*n)^2)*16 := by
        have hle' : γ ≤ γ^6 := le_self_pow₀ hg (by decide)
        apply mul_le_mul_of_nonneg_right (hroot.trans _) (by norm_num)
        gcongr
      _ = _ := by ring
  have h₂ : m^2 * (4*n*((1/h)^3*(e*4))) ≤ 16*128^2*γ^6*n^2*h := by
    calc
      _ ≤ (γ*h*(128*n)^2)*(4*(γ*h)*((1/h)^3*((γ*h)^2*4))) := by
        have hx : m^2 ≤ γ*h*(128*n)^2 := hroot.trans (by gcongr)
        gcongr
      _ = 16*128^2*γ^4*n^2*h := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have h₃ : m^2 * (8*n*((1/h)^4*(e*(Δ*(4*m))))) ≤ 32*128*γ^6*n^2*h := by
    calc
      _ = m^2 * (8*n*((1/h)^4*(e*(4*(Δ*m))))) := by ring
      _ ≤ (γ*h)^2 * (8*n*((1/h)^4*((γ*h)^2*(4*(γ*h*(128*n)))))) := by
        have hx : Δ*m ≤ γ*h*(128*n) := hdeg.trans (by gcongr)
        gcongr
      _ = 32*128*γ^5*n^2*h := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have h₄ : m^2 * (4*n^2*((1/h)^5*(e*(4*m)^2))) ≤ 64*γ^6*n^2*h := by
    calc
      _ ≤ (γ*h)^2 * (4*n^2*((1/h)^5*((γ*h)^2*(4*(γ*h))^2))) := by gcongr
      _ = _ := by field_simp; ring
  linarith only [h₁,h₂,h₃,h₄,show 0 ≤ γ^6*n^2*h by positivity]

universe u
variable {V G : Type u} [Fintype V] [Nonempty V] [DecidableEq V]
    [AddCommGroup G] [DecidableEq G]

omit [DecidableEq V] in
theorem path_bound (E : V → V → Prop) (F : Finset G) (hF : F.Nonempty)
    (hm : 0 < M) (hh : 0 < h) (hg : 1 ≤ γ) (hΔ : 0 ≤ Δ)
    (ht : 128 ≤ t) (hs : t/64 < n+1) (hn : n+1 ≤ Fintype.card V)
    (hr : (Fintype.card V:ℝ) ≤ γ*h)
    (halph : (M:ℝ) ≤ γ*h) (hroot : (M:ℝ)^2 ≤ γ*h*t^2) (hdeg : Δ*M ≤ γ*h*t)
    (hlog : log (Fintype.card V) ≤ t) (he : Green27.E F n ≤ t) :
    pathCost E F n h M Δ ≤ n*(22+6*log γ) + 7*t := by
  have hn' : 0 < n := by omega
  have hg₀ : 0 < γ := by linarith
  have hd := Fintype.card_pos (α := V)
  have hN := Fintype.card_pos (α := Path.Noise n)
  have hF' := card_pos.mpr (show (n • F).Nonempty from hF.nsmul)
  have hle : (n:ℝ) ≤ γ*h := (Nat.cast_le.mpr (Nat.le_of_succ_le hn)).trans hr
  have hedge : (Fintype.card (Edge E) : ℝ) ≤ (γ*h)^2 := by
    have hcard := Fintype.card_le_of_injective (fun e : Edge E => e.val) Subtype.val_injective
    rw [Fintype.card_prod,← sq] at hcard
    have hcard' : (Fintype.card (Edge E) : ℝ) ≤ (Fintype.card V : ℝ)^2 := by exact_mod_cast hcard
    exact hcard'.trans (by gcongr)
  let b := Path.budget n (Fintype.card (Edge E)) M (1/h) Δ
  have hb : 0 < b := by unfold b Path.budget; positivity
  have hw : (M:ℝ)^2 * b ≤ 2^20*γ^6*n^2*h :=
    path_weight M n (Fintype.card (Edge E)) h γ t Δ (by positivity) (by positivity)
      (by positivity) (by positivity) hg (by positivity) hΔ
      (by exact_mod_cast (show t ≤ 128*n by omega)) hle hedge halph hroot hdeg
  have hl := log_le_log (by positivity) hw
  rw [log_mul (by positivity) hb.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at hl
  have hf := factorial_log (by positivity : 0 < (n:ℝ)) n
  have hperm := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr (Path.noise_card n))
  rw [Nat.cast_pow,log_pow] at hperm
  have hl2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold pathCost
  rw [log_div (by positivity) (by positivity),log_pow,one_div,log_inv,
    Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
  unfold Green27.E at he
  push_cast at hl hperm ⊢
  have hn₀ : 0 ≤ (n:ℝ) := by positivity
  unfold b at hl
  rw [one_div] at hl
  linarith only [mul_le_mul_of_nonneg_left hl hn₀, mul_le_mul_of_nonneg_left hl2 hn₀,
    hf,hperm,hlog,he,log_natCast_nonneg h]

/-- At length t all required ratios may be bounded by the same γ. -/
structure Ratios (M d h t : ℕ) (γ Δ : ℝ) : Prop where
  one : 1 ≤ γ
  size : (d:ℝ) ≤ γ*h
  alphabet : (M:ℝ) ≤ γ*h
  root : (M:ℝ)^2 ≤ γ*h*t^2
  degree : Δ*M ≤ γ*h*t

lemma linear_cost {a b z v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hz : 0 ≤ z) (hA : 0 ≤ A) (hlog : log γ ≤ A*(1+z)) (hs : s ≤ r*t) :
    s*(a+b*log γ)+v*t ≤ ((a+b*A)*r+v)*t*(1+z) := by
  have hp : a + b * log γ ≤ (a+b*A)*(1+z) := by
    linarith only [mul_le_mul_of_nonneg_left hlog hb,mul_nonneg ha hz]
  have hs' : (s:ℝ) ≤ r*t := by exact_mod_cast hs
  have hx := mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ (a+b*A)*(1+z))
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) s),hx,
    show 0 ≤ v*t*z by positivity]

end Draw

end Green27.Entropy
