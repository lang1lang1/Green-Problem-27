import Green27.Reduction
import Green27.Construction
import Green27.TernaryConstruction
import Green27.CanonicalCounts
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Green27

open Finset
open scoped Pointwise
noncomputable section

/-- Minimum over admissible sets of at least two elements. The main results
use nontrivial groups of odd order, where the minimum is attained. -/
def minimum (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {n : ℕ | ∃ A : Finset G, A.card = n ∧ 2 ≤ n ∧ NoUniqueSums A}

def m (p : ℕ) : ℕ := minimum (ZMod p)

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

lemma minimum_le {A : Finset G} (ha : 2 ≤ A.card) (hu : NoUniqueSums A) :
    minimum G ≤ A.card :=
  Nat.sInf_le (s := {n : ℕ | ∃ B : Finset G, B.card = n ∧ 2 ≤ n ∧ NoUniqueSums B})
    ⟨A,rfl,ha,hu⟩

lemma minimum_spec (he : ∃ A : Finset G, 2 ≤ A.card ∧ NoUniqueSums A) :
    ∃ A : Finset G, A.card = minimum G ∧ 2 ≤ minimum G ∧ NoUniqueSums A := by
  obtain ⟨A,ha,hu⟩ := he
  exact Nat.sInf_mem (s := {n : ℕ | ∃ B : Finset G, B.card = n ∧ 2 ≤ n ∧ NoUniqueSums B})
    ⟨_,A,rfl,ha,hu⟩

lemma prime_spec (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ A : Finset (ZMod p), A.card = m p ∧ 2 ≤ m p ∧ NoUniqueSums A := by
  obtain ⟨_,_,f⟩ := prime_upper
  obtain ⟨A,ha,hu,_⟩ := f p hp hp3
  exact minimum_spec ⟨A,ha,hu⟩

lemma NoUniqueSums.map {A : Finset G} (hu : NoUniqueSums A)
    (f : G →+ H) (hi : Function.Injective f) :
    NoUniqueSums (A.map ⟨f,hi⟩) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  obtain ⟨c,hc,d,hd,e,hn⟩ := hu a ha b hb
  refine ⟨f c,mem_map.mpr ⟨c,hc,rfl⟩,f d,mem_map.mpr ⟨d,hd,rfl⟩,?_,?_⟩
  · exact (map_add f a b).symm.trans ((congrArg f e).trans (map_add f c d))
  · exact fun h => hn (h.imp (fun e => ⟨hi e.1,hi e.2⟩) (fun e => ⟨hi e.1,hi e.2⟩))

lemma prime_embedding (G : Type*) [AddCommGroup G] [Finite G] (p : ℕ)
    (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ f : ZMod p →+ G, Function.Injective f := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
  let U := AddSubgroup.zmultiples x
  have hU : Nat.card U = p := (Nat.card_zmultiples x).trans hx
  let e : ZMod p ≃+ U := (ZMod.ringEquivCongr hU.symm).toAddEquiv.trans
    (zmodAddCyclicAddEquiv (G := U) inferInstance)
  exact ⟨U.subtype.comp e.toAddMonoidHom,U.subtype_injective.comp e.injective⟩

lemma prime_subgroup_comparison (G : Type*) [AddCommGroup G] [Finite G] (p : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hd : p ∣ Nat.card G) :
    ∃ A : Finset G, A.card = m p ∧ 2 ≤ A.card ∧ NoUniqueSums A := by
  obtain ⟨A,hc,hm,hu⟩ := prime_spec p hp hp3
  obtain ⟨f,hf⟩ := prime_embedding G p hp hd
  exact ⟨A.map ⟨f,hf⟩,by rw [card_map,hc],by rw [card_map,hc]; exact hm,hu.map f hf⟩

lemma minFac_properties {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    n.minFac.Prime ∧ 3 ≤ n.minFac := by
  have hp := Nat.minFac_prime hn.ne'
  have hodd := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.minFac_dvd n))
  exact ⟨hp, by have := hp.two_le; omega⟩

lemma group_spec (G : Type*) [AddCommGroup G] [Finite G]
    (hn : 1 < Nat.card G) (ho : Odd (Nat.card G)) :
    ∃ A : Finset G, A.card = minimum G ∧ 2 ≤ minimum G ∧ NoUniqueSums A := by
  obtain ⟨hp,h3⟩ := minFac_properties hn ho
  obtain ⟨A,_,ha,hu⟩ := prime_subgroup_comparison G _ hp h3 (Nat.minFac_dvd _)
  exact minimum_spec ⟨A,ha,hu⟩

theorem prime_linear_lower (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    1 + Real.logb 2 p ≤ (m p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,hc,hm,hu⟩ := prime_spec p hp hp3
  rw [← hc]
  have hA : A.Nonempty := card_pos.mp (by omega)
  exact_mod_cast hu.diagonal.logb_le_card hA (by decide)

theorem m_ternary_upper (p : ℕ) (hp : p.Prime) (hp81 : 81 ≤ p) :
    (m p : ℝ) ≤ (Real.logb 3 p)^2/2 + 2 * Real.logb 3 p * Real.sqrt (Real.logb 3 p)
      + 2000 * Real.logb 3 p := by
  obtain ⟨A,ha,hu,h⟩ := ternary_upper p hp hp81
  exact (Nat.cast_le.mpr (minimum_le ha hu)).trans h

theorem group_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : Type*) [AddCommGroup G] [Finite G],
      1 < Nat.card G → Odd (Nat.card G) →
      (minimum G : ℝ) ≤ K * (Real.log (Nat.card G).minFac)^2 := by
  obtain ⟨K,hK,f⟩ := prime_upper
  refine ⟨K,hK,?_⟩
  intro G _ _ hn ho
  obtain ⟨hp,h3⟩ := minFac_properties hn ho
  obtain ⟨A,hc,ha,hu⟩ := prime_subgroup_comparison G _ hp h3 (Nat.minFac_dvd _)
  obtain ⟨B,hb,hv,hb'⟩ := f _ hp h3
  have h := minimum_le ha hu
  rw [hc] at h
  exact (Nat.cast_le.mpr (h.trans (minimum_le hb hv))).trans hb'

end
end Green27
