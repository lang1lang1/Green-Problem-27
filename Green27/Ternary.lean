import Green27.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open scoped Pointwise

namespace Green27

/-- Forgetting the order of two summands loses no sumset values. -/
theorem card_add_self_le {G : Type*} [AddCommGroup G] [DecidableEq G] (C : Finset G) :
    2 * (C+C).card ≤ C.card * (C.card+1) := by
  let f : Sym2 G → G := Sym2.lift ⟨(· + ·), add_comm⟩
  have h : (C+C).card ≤ C.sym2.card := by
    apply Finset.card_le_card_of_surjOn f
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact ⟨s(a,b), Finset.mk_mem_sym2_iff.mpr ⟨ha,hb⟩, rfl⟩
  rw [Finset.card_sym2, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm] at h
  exact (Nat.mul_le_mul_left 2 h).trans (Nat.mul_div_le _ _)

/-- A nontrivial representation of 3x must have a summand outside {x,z}. -/
private theorem outside {G : Type*} [AddCommGroup G]
    (h2 : ∀ a b : G, a+a=b+b → a=b)
    (h3 : ∀ a b : G, a+a+a=b+b+b → a=b)
    {x z u v w : G} (hs : x+x+x = u+v+w)
    (hn : ¬ (u=x ∧ v=x ∧ w=x)) :
    (u≠x ∧ u≠z) ∨ (v≠x ∧ v≠z) ∨ (w≠x ∧ w≠z) := by
  by_contra he
  have hu : u=x ∨ u=z := by tauto
  have hv : v=x ∨ v=z := by tauto
  have hw : w=x ∨ w=z := by tauto
  have hxz : x ≠ z := by
    intro e
    rw [← e] at hu hv hw
    exact hn ⟨hu.elim id id, hv.elim id id, hw.elim id id⟩
  rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    rcases hw with hw | hw <;> rw [hu,hv,hw] at hs
  · exact hn ⟨hu,hv,hw⟩
  · exact hxz (add_left_cancel hs)
  · rw [add_right_comm x z x] at hs
    exact hxz (add_left_cancel hs)
  · rw [add_assoc x z z, add_assoc x x x] at hs
    exact hxz (h2 _ _ (add_left_cancel hs))
  · rw [add_comm z x, add_right_comm x z x] at hs
    exact hxz (add_left_cancel hs)
  · rw [add_right_comm z x z] at hs
    exact hxz (h2 _ _ (add_right_cancel hs))
  · exact hxz (h2 _ _ (add_right_cancel hs))
  · exact hxz (h3 _ _ hs)

theorem ternary_add_self {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {C : Finset (ZMod p)} (hc : Ternary C) : NoUniqueSums (C+C) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega)))
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 3 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  have i2 : ∀ a b : ZMod p, a+a=b+b → a=b := by
    intro a b h
    rw [← two_mul, ← two_mul] at h
    exact mul_left_cancel₀ h2 h
  have i3 : ∀ a b : ZMod p, a+a+a=b+b+b → a=b := by
    intro a b h
    apply mul_left_cancel₀ h3
    linear_combination h
  apply pairing_transfer
  intro x hx y _
  obtain ⟨u,hu,v,hv,w,hw,hs,hn⟩ := hc x hx
  rcases outside i2 i3 (z := x+x-y) hs hn with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact ⟨u,hu,v,hv,w,hw,hs,h,fun e => k (eq_sub_iff_add_eq.mpr e)⟩
  · exact ⟨v,hv,u,hu,w,hw,by rw [hs, add_comm u v],h,fun e => k (eq_sub_iff_add_eq.mpr e)⟩
  · exact ⟨w,hw,u,hu,v,hv,by rw [hs]; abel,h,fun e => k (eq_sub_iff_add_eq.mpr e)⟩

end Green27
