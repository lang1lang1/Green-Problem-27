import Green27.WalkRows

/-!
Section 3, Lemma 3.1. The constants only depend on the degree c in the
number of requests and the constant C in the two density estimates.
-/

open Finset Real
open scoped Pointwise

namespace Green27.Walk

noncomputable section

def budget (c : ℕ) (C : ℝ) : ℕ := ⌈(2 * (c : ℝ) + 1) / rate C⌉₊

def iterations (c : ℕ) (C : ℝ) (w : ℕ) : ℕ := budget c C * ⌈log (w : ℝ)⌉₊

lemma rate_bounds {C : ℝ} (hC : 1 ≤ C) : 0 < rate C ∧ rate C ≤ 1 := by
  unfold rate
  have h : 0 < 2 * (2 * (1 + 3*(4*C))) := by linarith
  exact ⟨div_pos zero_lt_one h, (div_le_iff₀ h).mpr (by linarith)⟩

private lemma requests_bound {c N w t : ℕ} (hw : 2 ≤ w) (hN : N ≤ c * w ^ c * t) :
    N ≤ w^(2*c) * t := by
  rw [two_mul c, pow_add]
  exact hN.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.lt_pow_self hw).le))

private lemma contraction {l w c : ℕ} {ρ : ℝ} (hw : 2 ≤ w) (hr : ρ ≤ 1)
    (h : (2 * (c : ℝ) + 1) * log w ≤ ρ * l) :
    (1 - ρ)^l * (w : ℝ)^(2*c+1) ≤ 1 := by
  have hw' : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have he : (1 - ρ)^l ≤ exp (l * -ρ) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hr) (by linarith [add_one_le_exp (-ρ)]) _
  calc
    _ ≤ exp (l * -ρ) * (w : ℝ)^(2*c+1) :=
      mul_le_mul_of_nonneg_right he (pow_nonneg hw'.le _)
    _ = exp (l * -ρ + (2 * (c : ℝ) + 1) * log w) := by
      rw [exp_add, ← exp_log (pow_pos hw' (2*c+1)), log_pow]
      norm_num
    _ ≤ 1 := exp_le_one_iff.mpr (by linarith)

lemma iterations_suffice {w t N c : ℕ} {C : ℝ}
    (hw : 2 ≤ w) (hC : 1 ≤ C) (hN : N ≤ c*w^c*t) :
    (1-rate C)^(iterations c C w) * N ≤ (⌈(t : ℝ)/w⌉₊ : ℝ) := by
  obtain ⟨hr, hr'⟩ := rate_bounds hC
  have hw' : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hc : 2 * (c : ℝ) + 1 ≤ rate C * budget c C := by
    rw [mul_comm (rate C)]
    exact (div_le_iff₀ hr).mp (Nat.le_ceil ((2 * (c : ℝ) + 1) / rate C))
  have hi : (2 * (c : ℝ) + 1) * log w ≤ rate C * iterations c C w := by
    rw [iterations, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul hc (Nat.le_ceil _) (log_natCast_nonneg _)
      (mul_nonneg hr.le (Nat.cast_nonneg _))
  have hn : (N : ℝ) ≤ (w : ℝ)^(2*c)*t := by exact_mod_cast requests_bound hw hN
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ hw']
  calc
    _ ≤ (1-rate C)^(iterations c C w) * ((w : ℝ)^(2*c)*t) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
        (pow_nonneg (sub_nonneg.mpr hr') _)) hw'.le
    _ = (1-rate C)^(iterations c C w) * (w : ℝ)^(2*c+1) * t := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg t) (contraction hw hr' hi)

private lemma iterations_le (c : ℕ) (C : ℝ) {w : ℕ} (hw : 2 ≤ w) :
    (iterations c C w : ℝ) ≤ 3 * (budget c C : ℝ) * log w := by
  have h : 1/2 ≤ log (2 : ℝ) := by
    have hh := log_le_sub_one_of_pos (x := (2 : ℝ)⁻¹) (by norm_num)
    rw [log_inv] at hh
    linarith
  have hlog := h.trans (log_le_log (by norm_num) (show (2 : ℝ) ≤ w by exact_mod_cast hw))
  have hi := Nat.ceil_lt_add_one (log_natCast_nonneg w)
  rw [iterations, Nat.cast_mul, mul_comm (3 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

lemma error_length {c N w t : ℕ} (C : ℝ) (hw : 2 ≤ w) (hN : N ≤ c*w^c*t) :
    let l := iterations c C w
    l * 2^l * N ≤ w^(6 * budget c C + 2*c)*t := by
  intro l
  have h : 2^l ≤ w^(3 * budget c C) := by
    have hw' : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
    have hh : (2 : ℝ)^l ≤ (w : ℝ)^(3 * budget c C) := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow, Nat.cast_mul]
      norm_num
      apply le_trans _ (iterations_le c C hw)
      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        (by linarith [log_le_sub_one_of_pos (x := 2) (by norm_num)])
    exact_mod_cast hh
  have he : l * 2^l ≤ w^(6 * budget c C) := by
    rw [show 6 * budget c C = 3 * budget c C + 3 * budget c C by omega, pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans h) h
  rw [pow_add, mul_assoc (w ^ (6 * budget c C))]
  exact Nat.mul_le_mul he (requests_bound hw hN)

private lemma exponent_bound {c w : ℕ} {C : ℝ} (hw : 2 ≤ w) :
    let l := iterations c C w
    (((2*l+2)*(l+1) : ℕ) : ℝ) ≤ 2 * (3 * (budget c C : ℝ) + 1)^2 * (1 + log w)^2 := by
  intro l
  have hi : (l : ℝ) ≤ 3 * (budget c C : ℝ) * log w := iterations_le c C hw
  have hle : (l : ℝ) + 1 ≤ (3 * (budget c C : ℝ) + 1) * (1 + log w) := by
    nlinarith [log_natCast_nonneg w, Nat.cast_nonneg (α := ℝ) (budget c C)]
  push_cast
  rw [mul_assoc 2, ← mul_pow]
  have hs := pow_le_pow_left₀ (by positivity) hle 2
  nlinarith

private lemma short_length {w t : ℕ} (hw : 2 ≤ w) (ht : w ≤ t) :
    let k := ⌈(t : ℝ) / w⌉₊
    1 ≤ k ∧ k ≤ t ∧ √((k : ℝ)/t) ≤ 2 / √(w : ℝ) := by
  intro k
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hw0 : 0 < (w : ℝ) := by linarith
  have ht' : (w : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  refine ⟨Nat.ceil_pos.mpr (div_pos ht0 hw0),
    Nat.ceil_le.mpr (div_le_self ht0.le hw'), ?_⟩
  have hk : (k : ℝ) < t / (w : ℝ) + 1 := Nat.ceil_lt_add_one (div_pos ht0 hw0).le
  have hh : (1 : ℝ) ≤ t / (w : ℝ) := (one_le_div hw0).mpr ht'
  rw [sqrt_le_left (by positivity), div_pow, sq_sqrt hw0.le, div_le_iff₀ ht0]
  linarith [show (2 : ℝ)^2 / w * t = 4 * (t / (w : ℝ)) by ring]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma size_bound {c w t : ℕ} {C : ℝ} {A Z : Finset G} (hw : 2 ≤ w) (ht : w ≤ t)
    (scale : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      log (k • A).card ≤ log (t • A).card * √((k : ℝ)/t))
    (hcard : Z.card ≤ (⌈(t : ℝ)/w⌉₊ • A).card ^
      ((2 * iterations c C w + 2) * (iterations c C w + 1))) :
    log Z.card ≤ 4 * (3 * (budget c C : ℝ) + 1)^2 *
      log (t • A).card * (1 + log w)^2 / √(w : ℝ) := by
  let k := ⌈(t : ℝ)/w⌉₊
  let l := iterations c C w
  have hlog := log_natCast_nonneg (t • A).card
  by_cases hz : Z.card = 0
  · rw [hz, Nat.cast_zero, log_zero]
    positivity
  have hcard' : (Z.card : ℝ) ≤ ((k • A).card : ℝ)^((2 * l + 2) * (l+1)) := by
    exact_mod_cast hcard
  obtain ⟨hk, hkt, hs⟩ := short_length hw ht
  have hshort : log (k • A).card ≤ log (t • A).card * (2 / √(w : ℝ)) :=
    (scale k hk hkt).trans (mul_le_mul_of_nonneg_left hs hlog)
  apply (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hcard').trans
  rw [log_pow]
  apply (mul_le_mul (exponent_bound (c := c) (C := C) hw) hshort (log_natCast_nonneg _)
    (by positivity)).trans
  exact le_of_eq (by ring)

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  {p : Law α} {q : Law β} {r : Law γ} {v : α → G} {u : β → G} {z : γ → G}

/-- Lemma 3.1. D is the signed difference set, including zero. Each
nonzero difference has a random row in at least one orientation, and
the alphabet values lie in A. The scale hypothesis is equation (1).
Both estimates are uniform in w, t and the three alphabets. -/
theorem plant_bound {ω : G → Type*} [∀ d, Fintype (ω d)]
    (A D F : Finset G) (t w N c : ℕ) (C : ℝ)
    (hw : 2 ≤ w) (ht : w ≤ t) (hC : 1 ≤ C) (hN : N ≤ c * w^c * t)
    (hA : 0 ∈ A) (hD : D ⊆ A - A)
    (hv : ∀ x, v x ∈ A) (hu : ∀ y, u y ∈ A) (hz : ∀ b, z b ∈ A)
    (hF : 0 ∈ F) (hsym : ∀ f ∈ F, -f ∈ F)
    (ins : ∀ d ∈ D, d ≠ 0 →
      Nonempty (Rows (ω d) p q r v u z ⌈(t : ℝ)/w⌉₊ C F d) ∨
      Nonempty (Rows (ω d) p q r v u z ⌈(t : ℝ)/w⌉₊ C F (-d)))
    (scale : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      log (k • A).card ≤ log (t • A).card * √((k : ℝ)/t)) :
    ∃ (Z : Finset G) (L : ℕ),
      N • D ⊆ Z + L • F ∧
      log Z.card ≤ 4 * (3 * (budget c C : ℝ) + 1)^2 *
        log (t • A).card * (1 + log w)^2 / √(w : ℝ) ∧
      L ≤ w^(6 * budget c C + 2*c) * t := by
  obtain ⟨Z, hZ, hc⟩ := cover_of_rows A D F N _ (iterations c C w) C
    (short_length hw ht).1 hC hA hD hv hu hz hF hsym ins (iterations_suffice hw hC hN)
  exact ⟨Z, _, hZ, size_bound hw ht scale hc, error_length C hw hN⟩

end

end Green27.Walk

