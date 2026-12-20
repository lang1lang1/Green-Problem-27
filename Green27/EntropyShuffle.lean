import Green27.EntropyCoding

/-! Decoding a random permutation of two output slots per input. -/

noncomputable section
open Finset
open scoped Classical
namespace Green27.Entropy
namespace Shuffle

abbrev Slot (ι : Type*) := ι × Bool
abbrev Choice (ι β : Type*) := β × Slot ι × Slot ι

variable {Ω α β ι L : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    [DecidableEq ι] [Fintype ι] [Fintype β] [DecidableEq L]

/-- The decoder selects a partner and two distinct positions. The positions
remain ordered when their output letters coincide. -/
def weight (eligible : α → ι → β → Prop) (table : α → ι → β → Bool → L)
    (ρ : α → L → ℝ) (z : α × (Slot ι → L)) (i : ι) (c : Choice ι β) : ℝ :=
  if eligible z.1 i c.1 ∧ c.2.1 ≠ c.2.2 ∧
      z.2 c.2.1 = table z.1 i c.1 true ∧ z.2 c.2.2 = table z.1 i c.1 false then
    (ρ z.1 (z.2 c.2.1) * ρ z.1 (z.2 c.2.2))⁻¹
  else 0

def chosen (J : Ω → ι → β) (π : Ω → Equiv.Perm (Slot ι)) (ω : Ω) (i : ι) :
    Choice ι β := (J ω i, π ω (i,true), π ω (i,false))

omit [Fintype ι] [Fintype β] [DecidableEq β] [DecidableEq ι] [Fintype Ω] in
private lemma recover {J : Ω → ι → β} {π : Ω → Equiv.Perm (Slot ι)} {ω ω' : Ω}
    (h : chosen J π ω = chosen J π ω') :
    pair J π ω = pair J π ω' := by
  apply Prod.ext
  · exact funext fun i => (Prod.mk.inj (congrFun h i)).1
  · change π ω = π ω'
    apply Equiv.ext
    rintro ⟨i,b⟩
    have hp := Prod.mk.inj (Prod.mk.inj (congrFun h i)).2
    cases b
    · exact hp.2
    · exact hp.1

theorem shuffled_entropy (P : Walk.Law Ω)
    (X : Ω → α) (J : Ω → ι → β) (π : Ω → Equiv.Perm (Slot ι))
    (Y : Ω → Slot ι → L)
    (eligible : α → ι → β → Prop) (table : α → ι → β → Bool → L)
    (ρ : α → L → ℝ) (hρ : ∀ x a, 0 < ρ x a)
    (hj : ∀ ω i, eligible (X ω) i (J ω i))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = table (X ω) i (J ω i) b)
    {B : ℝ} (hB : 0 < B)
    (hm : ∑ ω, P.p ω * (∑ i, ∑ c, weight eligible table ρ (X ω, Y ω) i c)
      ≤ (Fintype.card ι : ℝ) * B) :
    cond P (pair J π) X ≤ cond P Y X + (Fintype.card ι : ℝ) * Real.log B +
      ∑ ω, P.p ω * (∑ a, Real.log (ρ (X ω) (Y ω a))) := by
  let w := weight eligible table ρ
  let C := chosen J π
  have hw : ∀ y i c, 0 ≤ w y i c := by
    intro y i c
    unfold w weight
    split
    · exact inv_nonneg.mpr (mul_nonneg (hρ _ _).le (hρ _ _).le)
    · exact le_rfl
  have he : ∀ ω i, w (pair X Y ω) i (C ω i) =
      (ρ (X ω) (Y ω (π ω (i,true))) * ρ (X ω) (Y ω (π ω (i,false))))⁻¹ := by
    intro ω i
    have hd : π ω (i,true) ≠ π ω (i,false) := (π ω).injective.ne (by simp)
    unfold w weight
    dsimp [pair, C, chosen]
    exact ite_eq_left ⟨hj ω i, hd, hy ω i true, hy ω i false⟩
  have hp : ∀ ω i, 0 < w (pair X Y ω) i (C ω i) := by
    intro ω i
    rw [he]
    exact inv_pos.mpr (mul_pos (hρ _ _) (hρ _ _))
  have hlog : ∀ ω, ∑ i, Real.log (w (pair X Y ω) i (C ω i)) =
      -∑ a, Real.log (ρ (X ω) (Y ω a)) := by
    intro ω
    rw [← Equiv.sum_comp (π ω) (fun a => Real.log (ρ (X ω) (Y ω a))),
      Fintype.sum_prod_type, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [he, Real.log_inv, Real.log_mul (hρ _ _).ne' (hρ _ _).ne', Fintype.sum_bool]
  have hcode := product_code P (pair X Y) C w hw hp hB hm
  simp_rw [hlog, mul_neg, sum_neg_distrib, sub_neg_eq_add] at hcode
  have hdec : H P (pair X (pair J π)) ≤ H P (pair (pair X Y) C) := by
    apply entropy_mono
    intro ω ω' h
    obtain ⟨hv,hc⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.mk.inj hv).1 (recover hc)
  unfold cond at hcode ⊢
  have combine (a b c d u v : ℝ) (hab : a ≤ b) (hh : b-c ≤ u+v) :
      a-d ≤ c-d+u+v := by linarith
  apply combine _ _ _ _ _ _ hdec
  convert hcode using 2
  congr 1

end Shuffle

end Green27.Entropy
