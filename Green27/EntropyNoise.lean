import Green27.EntropyDraws
import Mathlib.Data.Fintype.Perm

/-! Independent uniform permutations on the two matchings of a path. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy
namespace Path

variable {n : ℕ}

def marked (u : Slot (Fin n)) := edgeColor u.1 = true

abbrev Noise (n : ℕ) := Equiv.Perm {u : Slot (Fin n) // marked u} ×
    Equiv.Perm {u : Slot (Fin n) // ¬ marked u}

def shuffle (a : Noise n) : Equiv.Perm (Slot (Fin n)) :=
  (Equiv.sumCompl marked).symm.trans ((Equiv.sumCongr a.1 a.2).trans (Equiv.sumCompl marked))

lemma shuffle_left (a : Noise n) (u : {u : Slot (Fin n) // marked u}) :
    shuffle a u.val = (a.1 u).val := by
  change shuffle a ((Equiv.sumCompl marked) (.inl u)) = _
  simp [shuffle]

lemma shuffle_right (a : Noise n) (u : {u : Slot (Fin n) // ¬ marked u}) :
    shuffle a u.val = (a.2 u).val := by
  change shuffle a ((Equiv.sumCompl marked) (.inr u)) = _
  simp [shuffle]

lemma shuffle_injective : Function.Injective (@shuffle n) := by
  intro a b h
  apply Prod.ext
  · apply Equiv.ext
    intro u
    exact Subtype.ext ((shuffle_left a u).symm.trans ((congrFun (congrArg DFunLike.coe h)
      u.val).trans (shuffle_left b u)))
  · apply Equiv.ext
    intro u
    exact Subtype.ext ((shuffle_right a u).symm.trans ((congrFun (congrArg DFunLike.coe h)
      u.val).trans (shuffle_right b u)))

lemma shuffle_color (a : Noise n) (u : Slot (Fin n)) :
    edgeColor (shuffle a u).1 = edgeColor u.1 := by
  by_cases hu : marked u
  · let v : {u : Slot (Fin n) // marked u} := ⟨u,hu⟩
    rw [show shuffle a u = (a.1 v).val from shuffle_left a v]
    exact Eq.trans (a.1 v).property (Eq.symm hu)
  · let v : {u : Slot (Fin n) // ¬ marked u} := ⟨u,hu⟩
    rw [show shuffle a u = (a.2 v).val from shuffle_right a v]
    have hv := (a.2 v).property
    unfold marked at hu hv
    simp only [Bool.not_eq_true] at hu hv
    exact hv.trans hu.symm

private lemma factorial_min {a b : ℕ} (he : a+b = n+n) :
    n.factorial ^ 2 ≤ a.factorial * b.factorial := by
  have hc := Nat.choose_le_middle b (a+b)
  rw [show (a+b)/2 = n by omega] at hc
  have ha := Nat.add_choose_mul_factorial_mul_factorial a b
  have hn := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← he] at hn
  rw [sq]
  apply le_of_mul_le_mul_left _ (Nat.choose_pos (show n ≤ a+b by omega))
  rw [← mul_assoc,← mul_assoc,hn,← ha]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

theorem noise_card (n : ℕ) : n.factorial ^ 2 ≤ Fintype.card (Noise n) := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm]
  apply factorial_min
  have he := Fintype.card_congr (Equiv.sumCompl (@marked n))
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_two] at he
  exact he

variable {C B D α β : Type*} [Fintype C] [Fintype B] [Fintype D]
  [Nonempty C] [Nonempty B] [Nonempty D] [DecidableEq α] [DecidableEq β]

/-- A fresh uniform factor does not affect the distribution on the other factors. -/
lemma noise_sum (f : B × D → ℝ) :
    (∑ ω : (C × B) × D, (Walk.Law.flat _).p ω * f (ω.1.2,ω.2)) =
      ∑ ω : B × D, (Walk.Law.flat _).p ω * f ω := by
  simp only [Walk.Law.flat,Fintype.card_prod,Nat.cast_mul,← mul_sum]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁ := C),Fintype.sum_prod_type (α₁ := B)]
  simp only [sum_const, card_univ,nsmul_eq_mul, mul_assoc]
  field_simp

lemma noise_mass (X : B × D → α) (x : α) :
    mass (Walk.Law.flat ((C × B) × D)) (fun ω => X (ω.1.2,ω.2)) x =
    mass (Walk.Law.flat _) X x := by
  simpa only [mass,sum_filter,mul_ite,mul_one,mul_zero] using
    noise_sum (C := C) (fun ω => if X ω = x then (1:ℝ) else 0)

lemma noise_entropy (X : B × D → α) :
    H (Walk.Law.flat ((C × B) × D)) (fun ω => X (ω.1.2,ω.2)) =
    H (Walk.Law.flat _) X := by
  unfold H
  simp_rw [noise_mass]
  exact congrArg Neg.neg (noise_sum (C := C) (fun ω => Real.log (mass (Walk.Law.flat _) X (X ω))))

lemma noise_atom (Z : (C × B) × D → α) (f : C → β) (hf : Function.Injective f)
    (hz : ∀ c c' b d, Z ((c,b),d) = Z ((c',b),d)) (ω₀ : (C × B) × D) :
    mass (Walk.Law.flat _) (fun ω => (Z ω,f ω.1.1)) (Z ω₀,f ω₀.1.1) ≤
      mass (Walk.Law.flat _) Z (Z ω₀) / Fintype.card C := by
  have hc : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let X := univ.filter (fun ω => (Z ω,f ω.1.1) = (Z ω₀,f ω₀.1.1))
  let Y := univ.filter (fun ω => Z ω = Z ω₀)
  let g (t : ((C × B) × D) × C) := ((t.2,t.1.1.2),t.1.2)
  have mem (t) (ht : t ∈ X ×ˢ (univ : Finset C)) : g t ∈ Y :=
    mem_filter.mpr ⟨mem_univ _,(hz _ t.1.1.1 _ _).trans
      (Prod.mk.inj (mem_filter.mp (mem_product.mp ht).1).2).1⟩
  have inj : Set.InjOn g ↑(X ×ˢ (univ : Finset C)) := by
    rintro ⟨⟨⟨c,b⟩,d⟩,u⟩ h ⟨⟨⟨c',b'⟩,d'⟩,u'⟩ h' eq
    have h₁ := hf (Prod.mk.inj (mem_filter.mp (mem_product.mp h).1).2).2
    have h₂ := hf (Prod.mk.inj (mem_filter.mp (mem_product.mp h').1).2).2
    obtain ⟨e,ed⟩ := Prod.mk.inj eq
    obtain ⟨eu,eb⟩ := Prod.mk.inj e
    exact Prod.ext (Prod.ext (Prod.ext (h₁.trans h₂.symm) eb) ed) eu
  have le : (X ×ˢ (univ : Finset C)).card ≤ Y.card := card_le_card_of_injOn g mem inj
  rw [card_product,card_univ] at le
  rw [le_div_iff₀ hc]
  simp only [mass,Walk.Law.flat,sum_const,nsmul_eq_mul]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (show (X.card:ℝ)*Fintype.card C ≤ Y.card
    by exact_mod_cast le) (by positivity)

end Path

end Green27.Entropy
