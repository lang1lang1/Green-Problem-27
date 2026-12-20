import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-!
# Simultaneous merges in Sections 2 and 6

The covered vertices have a symmetric adjacency relation. A terminal
vertex may attach directly to a root or receive a stored formula.
Choose a maximal independent set and eliminate the larger side of the
resulting cut. Every merge then uses one edge.
-/

namespace Green27
open Finset

variable {V : Type*}

/-- A vertex with a terminal formula needs no active neighbor. -/
theorem merging (B : Finset V) (R : V → V → Prop) (T : V → Prop)
    (hs : ∀ i j, R i j → R j i)
    (hc : ∀ i ∈ B, T i ∨ ∃ j ∈ B, j ≠ i ∧ R i j) :
    ∃ L ⊆ B, B.card ≤ 2*L.card ∧
      ∀ i ∈ L, T i ∨ ∃ j ∈ B, j ∉ L ∧ R i j := by
  classical
  let independent := fun J : Finset V => ∀ i ∈ J, ∀ j ∈ J, j ≠ i → ¬ R i j
  let F := B.powerset.filter independent
  have hne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
    simp [independent]⟩⟩
  obtain ⟨J,hJ,hm⟩ := F.exists_max_image Finset.card hne
  obtain ⟨hJB,hind⟩ := mem_filter.mp hJ
  have hsub := mem_powerset.mp hJB
  by_cases hlarge : B.card ≤ 2*J.card
  · refine ⟨J,hsub,hlarge,?_⟩
    intro i hi
    rcases hc i (hsub hi) with h|⟨j,hj,hn,hr⟩
    · exact .inl h
    exact .inr ⟨j,hj,fun hj' => hind i hi j hj' hn hr, hr⟩
  refine ⟨B \ J,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset hsub]
    have := card_le_card hsub
    omega
  intro i hi
  obtain ⟨hiB,hni⟩ := mem_sdiff.mp hi
  right
  by_contra! h
  have hnon (j) (hj : j ∈ J) : ¬ R i j :=
    h j (hsub hj) (fun he => (mem_sdiff.mp he).2 hj)
  have hiJ : insert i J ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hiB hsub), ?_⟩
    intro j hj k hk hkj hr
    rcases mem_insert.mp hj with rfl|hjJ
    · rcases mem_insert.mp hk with rfl|hkJ
      · exact hkj rfl
      · exact hnon _ hkJ hr
    · rcases mem_insert.mp hk with rfl|hkJ
      · exact hnon _ hjJ (hs _ _ hr)
      · exact hind _ hjJ _ hkJ hkj hr
  have hle := hm _ hiJ
  rw [card_insert_of_notMem hni] at hle
  omega

/-- Apply the cut to the covered part of a larger active set. Neighbor
targets are required to be active and distinct from the source. -/
theorem merging_from_covered (A B : Finset V) (R : V → V → Prop) (T : V → Prop)
    (hBA : B ⊆ A)
    (hs : ∀ i j, R i j → R j i)
    (hc : ∀ i ∈ B, T i ∨ ∃ j ∈ A, j ≠ i ∧ R i j) :
    ∃ L ⊆ A, B.card ≤ 2*L.card ∧
      ∀ i ∈ L, T i ∨ ∃ j ∈ A, j ∉ L ∧ R i j := by
  classical
  let U := A.filter (fun i => T i ∨ ∃ j ∈ A, j ≠ i ∧ R i j)
  have hsub : B ⊆ U := fun ⦃i⦄ hi => mem_filter.mpr ⟨hBA hi,hc i hi⟩
  have hua : U ⊆ A := filter_subset _ _
  have hall : ∀ i ∈ U, T i ∨ ∃ j ∈ U, j ≠ i ∧ R i j := by
    intro i hi
    obtain ⟨hia,ht⟩ := mem_filter.mp hi
    rcases ht with ht|⟨j,hj,hn,hr⟩
    · exact .inl ht
    exact .inr ⟨j,mem_filter.mpr ⟨hj,.inr ⟨i,hia,hn.symm,hs _ _ hr⟩⟩,hn,hr⟩
  obtain ⟨L,hl,hcard,h⟩ := merging U R T hs hall
  refine ⟨L,hl.trans hua,(card_le_card hsub).trans hcard,?_⟩
  intro i hi
  rcases h i hi with ht|⟨j,hj,hn,hr⟩
  · exact .inl ht
  exact .inr ⟨j,hua hj,hn,hr⟩

end Green27
