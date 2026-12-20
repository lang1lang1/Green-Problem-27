import Green27.Canonical
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Reduction of the group-order bound to growth at one length (Section 2). -/

namespace Green27
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma NoUniqueSums.translate {A : Finset G} (h : NoUniqueSums A) (a : G) :
    NoUniqueSums (A.image (· - a)) := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,c,hc,e,ne⟩ := h x hx y hy
  refine ⟨b-a,mem_image_of_mem _ hb,c-a,mem_image_of_mem _ hc,?_,?_⟩
  · rw [sub_add_sub_comm, e, sub_add_sub_comm]
  · simpa only [sub_left_inj] using ne

/-- A subset sum is in the iterated sumset at its length. -/
theorem subset_sum_mem {B S : Finset G} (hs : S ⊆ B) :
    (∑ x ∈ S, x) ∈ S.card • B := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,add_comm S.card,add_nsmul,one_nsmul]
    exact add_mem_add (hs (mem_insert_self _ _)) (ih ((subset_insert _ _).trans hs))

/-- A subset with distinct subsums contributes one value for each K-subset. -/
theorem choose_le_sumset {B S : Finset G} (hs : S ⊆ B)
    (hd : ∀ U ⊆ S, ∀ V ⊆ S, (∑ y ∈ U, y) = (∑ y ∈ V, y) → U = V) (K : ℕ) :
    S.card.choose K ≤ (K • B).card := by
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun U => ∑ y ∈ U, y)
  · intro U hu
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hu
    exact hcard ▸ subset_sum_mem (hsub.trans hs)
  · intro U hu V hv
    exact hd U (mem_powersetCard.mp hu).1 V (mem_powersetCard.mp hv).1

lemma support_length {d K L : ℕ} (hk : 0 < K) (h : d.choose K ≤ L^K) :
    d ≤ K * (L+1) := by
  have hp : ((d + 1 - K : ℕ) : ℝ) ^ K ≤ (d.choose K : ℝ) * (K.factorial : ℝ) :=
    (div_le_iff₀ (by exact_mod_cast K.factorial_pos : 0 < (K.factorial : ℝ))).mp
      (Nat.pow_le_choose K d)
  have hnat : (d+1-K)^K ≤ d.choose K * K.factorial := by exact_mod_cast hp
  have hb := hnat.trans (Nat.mul_le_mul h (Nat.factorial_le_pow K))
  rw [← mul_pow, Nat.pow_le_pow_iff_left hk.ne', Nat.mul_comm L] at hb
  rw [Nat.mul_add,Nat.mul_one]
  omega

variable [Finite G]

omit [DecidableEq G] in
private theorem subgroup_card_le {H : AddSubgroup G} {T : Finset G}
    (h : ∀ x ∈ H, x ∈ T) : Nat.card H ≤ T.card := by
  rw [← Nat.card_eq_finsetCard T]
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val, h x.val x.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun y : T => y.val) e))

omit [DecidableEq G] in
theorem minFac_le_subgroup {H : AddSubgroup G} (hh : H ≠ ⊥) :
    (Nat.card G).minFac ≤ Nat.card H :=
  Nat.minFac_le_of_dvd ((H.one_lt_card_iff_ne_bot).mpr hh) H.card_addSubgroup_dvd_card

theorem minFac_le_two_pow {A : Finset G} (hA : A.Nonempty) (ha : NoUniqueSums A) :
    (Nat.card G).minFac ≤ 2^A.card := by
  obtain ⟨a,_,H,hH,hs⟩ := canonical_subsets A hA ha
  let B := A.image (· - a)
  let T := B.powerset.image fun S => ∑ x ∈ S, x
  have hT : ∀ x ∈ H, x ∈ T := by
    intro x hx
    obtain ⟨S,hS,e,_⟩ := hs x hx
    exact mem_image.mpr ⟨S,mem_powerset.mpr hS,e⟩
  apply (minFac_le_subgroup hH).trans
  refine (subgroup_card_le hT).trans (Finset.card_image_le.trans ?_)
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) card_image_le

/-- A single sumset estimate on normalized inputs controls the least prime
divisor of the ambient group order. -/
theorem minFac_of_growth {A : Finset G} (hA : A.Nonempty) (ha : NoUniqueSums A)
    {K L : ℕ} (hk : 0 < K)
    (growth : ∀ B : Finset G, B.card = A.card → 0 ∈ B → NoUniqueSums B →
       (K • B).card ≤ L^K) :
    (Nat.card G).minFac ≤ (L^K)^(L+1) := by
  obtain ⟨a,ha',H,hH,hs⟩ := canonical_subsets A hA ha
  let B := A.image (· - a)
  have h0 : 0 ∈ B := mem_image.mpr ⟨a,ha', sub_self _⟩
  have he : B.card = A.card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hb := growth B he h0 (ha.translate a)
  have cover : ∀ x ∈ H, x ∈ (L+1) • (K • B) := by
    intro x hx
    obtain ⟨S,hS,e,hd⟩ := hs x hx
    have hlen := support_length hk ((choose_le_sumset hS hd K).trans hb)
    rw [← mul_nsmul]
    exact e ▸ nsmul_subset_nsmul_right h0 hlen (subset_sum_mem hS)
  exact (minFac_le_subgroup hH).trans ((subgroup_card_le cover).trans
    (card_nsmul_le.trans (Nat.pow_le_pow_left hb _)))

end Green27
