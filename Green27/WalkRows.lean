import Green27.WalkSlots

/-! The two-list estimate for the signed sums in Section 3. -/

open Finset
open scoped Pointwise

namespace Green27.Walk

noncomputable section

variable {α β γ W : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype W]

def Law.mix (p : Law α) (q : Law β) : Law (α ⊕ β) where
  p := Sum.elim (fun x => p.p x * (1/2)) (fun y => q.p y * (1/2))
  positive := by
    rintro (x | y)
    · exact mul_pos (p.positive x) (by norm_num)
    · exact mul_pos (q.positive y) (by norm_num)
  total := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sum_mul, p.total, q.total]
    norm_num

def Law.unit : Law Unit where
  p _ := 1
  positive _ := zero_lt_one
  total := by simp

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

private lemma inlHit (p : Law α) (q : Law β) (x t : α) :
    (p.mix q).hit (.inl x) (.inl t) = 2 * p.hit x t := by
  by_cases h : x = t
  · simp [Law.mix, Law.hit, h]
  · simp [Law.hit, h]

private lemma inrHit (p : Law α) (q : Law β) (x t : β) :
    (p.mix q).hit (.inr x) (.inr t) = 2 * q.hit x t := by
  by_cases h : x = t
  · simp [Law.mix, Law.hit, h]
  · simp [Law.hit, h]

variable {k : ℕ} {C : ℝ}

private lemma firstSpread (P : Law W) (p : Law α) (q : Law β) (r : Law γ) (X : W → α)
    (hk : 1 ≤ k) (hC : 1 ≤ C) (h : ∀ x, P.mean (fun w => p.hit (X w) x) ≤ C * k) :
    Spread P (p.mix q) (r.mix Law.unit) (fun w => .inl (X w)) (fun _ => .inr ()) k (4*C) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hck := one_le_mul_of_one_le_of_one_le hC hk'
  have hck2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hk' (by decide : 2 ≠ 0)) (by linarith : 0 ≤ C)
  constructor
  · rintro (x | x)
    · simp only [inlHit, Law.mul_left]
      linarith [h x]
    · simp [Law.hit, Law.const]; linarith
  · rintro (y | ⟨⟩)
    · simp [Law.hit, Law.const]; linarith
    · rw [Law.const, inrHit]
      simp only [Law.unit, Law.hit, ite_true, inv_one, mul_one]
      linarith
  · rintro (x | x) (y | ⟨⟩)
    · simp [Law.hit, Law.const]; linarith
    · simp only [inlHit, inrHit, Law.mul_right, Law.mul_left]
      have hunit : Law.unit.hit () () = 1 := by simp [Law.unit, Law.hit]
      rw [hunit]
      linarith [h x]
    · simp [Law.hit, Law.const]; linarith
    · simp [Law.hit, Law.const]; linarith

private lemma secondSpread {P : Law W} (p : Law α) {q : Law β} {r : Law γ}
    {Y : W → β} {Z : W → γ} (hC : 1 ≤ C) (h : Spread P q r Y Z k C) :
    Spread P (p.mix q) (r.mix Law.unit) (fun w => .inr (Y w)) (fun w => .inl (Z w)) k (4*C) := by
  have hck := mul_nonneg (show 0 ≤ C by linarith) (Nat.cast_nonneg (α := ℝ) k)
  have hck2 := mul_nonneg (show 0 ≤ C by linarith) (sq_nonneg (k : ℝ))
  constructor
  · rintro (x | x)
    · simp [Law.hit, Law.const]; linarith
    · simp only [inrHit, Law.mul_left]
      linarith [h.first x]
  · rintro (y | ⟨⟩)
    · simp only [inlHit, Law.mul_left]
      linarith [h.second y]
    · simp [Law.hit, Law.const]; linarith
  · rintro (x | x) (y | ⟨⟩)
    · simp [Law.hit, Law.const]; linarith
    · simp [Law.hit, Law.const]; linarith
    · simp only [inrHit, inlHit]
      calc
        _ = P.mean (fun w => 4 * (q.hit (Y w) x * r.hit (Z w) y)) := P.eq (fun w => by ring)
        _ ≤ _ := by rw [Law.mul_left]; linarith [h.pair x y]
    · simp [Law.hit, Law.const]; linarith

variable {G : Type*} [AddCommGroup G]

/-- A random row representing δ, with reference laws shared across rows.
The last alphabet can be Unit with value zero for a single positive letter.
The hit functions divide the probability of the indicated atom by its
reference probability. -/
structure Rows (W : Type*) [Fintype W] (p : Law α) (q : Law β) (r : Law γ)
    (v : α → G) (u : β → G) (t : γ → G) (k : ℕ) (C : ℝ) (F : Finset G) (δ : G) where
  P : Law W
  X : W → α
  Y : W → β
  Z : W → γ
  error : ∀ w, δ - (u (Y w) + t (Z w) - v (X w)) ∈ F
  xbound : ∀ x, P.mean (fun w => p.hit (X w) x) ≤ C * k
  yzbound : Spread P q r Y Z k C

variable {p : Law α} {q : Law β} {r : Law γ} {v : α → G} {u : β → G} {t : γ → G}
  {F : Finset G} {δ : G}

lemma Rows.insert (h : Rows W p q r v u t k C F δ) (hk : 1 ≤ k) (hC : 1 ≤ C) :
    CanInsert W (p.mix q) (r.mix Law.unit) (Sum.elim v u) (Sum.elim t (fun _ => 0)) k (4*C) F δ := by
  refine ⟨h.P, fun w => .inl (h.X w), fun w => .inr (h.Y w),
    fun _ => .inr (), fun w => .inl (h.Z w),
    firstSpread h.P p q r h.X hk hC h.xbound, secondSpread p hC h.yzbound, ?_⟩
  intro w
  simpa using h.error w

/-- One positive summand is the special case of a deterministic zero in the second slot. -/
def Rows.single (P : Law W) (X : W → α) (Y : W → β)
    (hk : 1 ≤ k) (hC : 1 ≤ C) (he : ∀ w, δ - (u (Y w) - v (X w)) ∈ F)
    (hx : ∀ x, P.mean (fun w => p.hit (X w) x) ≤ C * k)
    (hy : ∀ y, P.mean (fun w => q.hit (Y w) y) ≤ C * k) :
    Rows W p q Law.unit v u (fun _ => 0) k C F δ := by
  refine ⟨P, X, Y, fun _ => (), ?_, hx, hy, ?_, ?_⟩
  · simpa using he
  · rintro ⟨⟩
    rw [Law.const, show Law.unit.hit () () = 1 by simp [Law.unit, Law.hit]]
    exact one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast hk)
  · rintro y ⟨⟩
    simp only [show Law.unit.hit () () = 1 by simp [Law.unit, Law.hit], mul_one]
    exact (hy y).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by exact_mod_cast hk) (by decide : 2 ≠ 0)) (by linarith))

variable [DecidableEq G]

def rate (C : ℝ) : ℝ := 1 / (2 * (2 * (1 + 3*(4*C))))

/-- Explicit finite covering estimate for the original hypotheses of Lemma 3.1. -/
theorem cover_of_rows {ω : G → Type*} [∀ d, Fintype (ω d)]
    (A D F : Finset G) (N k l : ℕ) (C : ℝ) (hk : 1 ≤ k) (hC : 1 ≤ C)
    (hA : 0 ∈ A) (hD : D ⊆ A - A)
    (hv : ∀ x, v x ∈ A) (hu : ∀ y, u y ∈ A) (ht : ∀ z, t z ∈ A)
    (hF : 0 ∈ F) (hsym : ∀ f ∈ F, -f ∈ F)
    (ins : ∀ d ∈ D, d ≠ 0 → Nonempty (Rows (ω d) p q r v u t k C F d) ∨
      Nonempty (Rows (ω d) p q r v u t k C F (-d)))
    (hl : (1 - rate C)^l * N ≤ k) :
    ∃ Z : Finset G, N • D ⊆ Z + (l * 2^l * N) • F ∧
      Z.card ≤ (k • A).card ^ ((2 * l + 2) * (l+1)) := by
  have : NeZero k := ⟨by omega⟩
  apply two_lists (ω := ω) (p.mix q) (r.mix Law.unit) (Sum.elim v u)
    (Sum.elim t (fun _ => 0)) A D F N l (4*C) (by linarith) hA hD _ _ hF hsym _ hl
  · rintro (x | y)
    · exact hv x
    · exact hu y
  · rintro (z | _)
    · exact ht z
    · exact hA
  · intro d hd hne
    rcases ins d hd hne with ⟨⟨I⟩⟩ | ⟨⟨I⟩⟩
    · exact Or.inl (I.insert hk hC)
    · exact Or.inr (I.insert hk hC)

end

end Green27.Walk

