import Green27.CanonicalCounts

/-!
# Incidences in the two lowest positive levels

A vertex is a letter that occurs in a member of the family. A size-two
multiset with distinct letters contributes one incidence at each end.
A singleton or a double contributes two incidences at its only vertex.
-/

namespace Green27.Clique

variable {ι : Type*} [DecidableEq ι] {F : Finset (Multiset ι)} {i j : ι}

def vertices (F : Finset (Multiset ι)) := F.biUnion Multiset.toFinset

def neighbors (F : Finset (Multiset ι)) (i : ι) :=
  (vertices F).filter fun j => j ≠ i ∧ ({i,j} : Multiset ι) ∈ F

def avoid (F : Finset (Multiset ι)) (i : ι) := F.filter (i ∉ ·)
def through (F : Finset (Multiset ι)) (i : ι) := F.filter (i ∈ ·)

def cost (F : Finset (Multiset ι)) (i : ι) : ℕ :=
  if ({i,i} : Multiset ι) ∈ F then 2 else 1

theorem mem_vertices : i ∈ vertices F ↔ ∃ s ∈ F, i ∈ s := by
  simp only [vertices, Finset.mem_biUnion, Multiset.mem_toFinset]

theorem singleton_mem (hf : Hereditary F) (hi : i ∈ vertices F) :
    ({i} : Multiset ι) ∈ F := by
  obtain ⟨s, hs, hm⟩ := mem_vertices.mp hi
  exact hf s hs _ (Multiset.singleton_le.mpr hm)

omit [DecidableEq ι] in
theorem pair_mem (hf : Hereditary F) {s : Multiset ι} (hs : s ∈ F) (hi : i ∈ s) (hj : j ∈ s)
    (hne : j ≠ i) : ({i,j} : Multiset ι) ∈ F := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
  exact hf _ hs _ (Multiset.cons_le_cons i (Multiset.singleton_le.mpr
    ((Multiset.mem_cons.mp hj).resolve_left hne)))

theorem mem_neighbors : j ∈ neighbors F i ↔ j ≠ i ∧ ({i,j} : Multiset ι) ∈ F := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
  exact Finset.mem_filter.mpr ⟨mem_vertices.mpr ⟨_,h.2,by simp⟩, h⟩

theorem neighbors_subset (F : Finset (Multiset ι)) (i : ι) : neighbors F i ⊆ vertices F :=
  Finset.filter_subset _ _

theorem neighbor_symm (h : j ∈ neighbors F i) : i ∈ neighbors F j :=
  mem_neighbors.mpr ⟨(mem_neighbors.mp h).1.symm,
    by rw [Multiset.pair_comm]; exact (mem_neighbors.mp h).2⟩

theorem self_not_neighbor (F : Finset (Multiset ι)) (i : ι) : i ∉ neighbors F i :=
  fun h => (mem_neighbors.mp h).1 rfl

theorem avoid_hereditary (hf : Hereditary F) (i : ι) : Hereditary (avoid F i) := by
  intro s hs t ht
  obtain ⟨hmem, hn⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hf s hmem t ht, fun h => hn (Multiset.mem_of_le ht h)⟩

theorem split_card (F : Finset (Multiset ι)) (i : ι) :
    F.card = (avoid F i).card + (through F i).card := by
  rw [add_comm]
  exact (Finset.card_filter_add_card_filter_not (s := F) (fun s => i ∈ s)).symm

private def edge (i j : ι) : Multiset ι := {i,j}

private theorem edge_inj (i : ι) : Function.Injective (edge i) := by
  intro j k he
  have hm : Multiset.count j (edge i j) = Multiset.count j (edge i k) := by rw [he]
  by_contra h
  simp [edge, Multiset.count_cons, h] at hm

private def tokens (F : Finset (Multiset ι)) (i : ι) : Finset (Multiset ι) :=
  if edge i i ∈ F then {{i},edge i i} else {{i}}

private theorem short_eq (hf : Hereditary F) (hi : i ∈ vertices F) :
    through (lowLevels F) i = tokens F i ∪ (neighbors F i).image (edge i) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hs', hsi⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsF, hp, hle⟩ := Finset.mem_filter.mp hs'
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hsi
    rw [Multiset.card_cons] at hle
    by_cases ht : t.card = 0
    · rw [Multiset.card_eq_zero.mp ht]
      apply Finset.mem_union_left
      unfold tokens
      split <;> simp
    · obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp (show t.card = 1 by omega)
      change edge i j ∈ F at hsF
      by_cases hji : j = i
      · subst j
        apply Finset.mem_union_left
        rw [tokens, ite_eq_left hsF]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j,mem_neighbors.mpr ⟨hji,hsF⟩,rfl⟩)
  · intro hs
    rcases Finset.mem_union.mp hs with h|h
    · have hm := singleton_mem hf hi
      unfold tokens at h
      split at h
      · rename_i he
        rcases Finset.mem_insert.mp h with h|h
        · subst s; simp [through, lowLevels, hm]
        · rw [Finset.mem_singleton.mp h]
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨he,by simp [edge],by simp [edge]⟩,by simp [edge]⟩
      · rw [Finset.mem_singleton.mp h]
        simp [through, lowLevels, hm]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(mem_neighbors.mp hj).2,by simp [edge],by simp [edge]⟩,by simp [edge]⟩

private theorem tokens_eq_card (F : Finset (Multiset ι)) (i : ι) :
    (tokens F i).card = cost F i := by
  have hne : ({i} : Multiset ι) ≠ edge i i := by
    intro he
    have := congrArg Multiset.card he
    simp [edge] at this
  unfold tokens cost
  split
  · rename_i hm
    rw [ite_eq_left (show ({i,i} : Multiset ι) ∈ F from hm), Finset.card_pair hne]
  · rename_i hm
    rw [ite_eq_right (show ({i,i} : Multiset ι) ∉ F from hm), Finset.card_singleton]

private theorem tokens_disjoint (F : Finset (Multiset ι)) (i : ι) :
    Disjoint (tokens F i) ((neighbors F i).image (edge i)) := by
  apply Finset.disjoint_left.mpr
  intro s hs he
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
  have hn := (mem_neighbors.mp hj).1
  have hne : edge i j ≠ ({i} : Multiset ι) := by
    intro h
    have := congrArg Multiset.card h
    simp [edge] at this
  have hi := (edge_inj i).ne hn
  unfold tokens at hs
  split at hs <;> simp [hi, hne] at hs

theorem delete_cost (hf : Hereditary F) (hi : i ∈ vertices F) :
    (lowLevels F).card = (lowLevels (avoid F i)).card + (cost F i + (neighbors F i).card) := by
  have he : avoid (lowLevels F) i = lowLevels (avoid F i) := by
    ext s
    simp only [avoid,lowLevels,Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [split_card (lowLevels F) i, he, short_eq hf hi, Finset.card_union_of_disjoint
    (tokens_disjoint F i), tokens_eq_card, Finset.card_image_of_injective _ (edge_inj i)]

private def incidence (s : Multiset ι) : ℕ := if s.toFinset.card = 1 then 2 else 1

private theorem local_sum (hf : Hereditary F) (hi : i ∈ vertices F) :
    ∑ s ∈ lowLevels F, (if i ∈ s then incidence s else 0) =
      2 * cost F i + (neighbors F i).card := by
  rw [← Finset.sum_filter]
  change ∑ s ∈ through (lowLevels F) i, incidence s = _
  rw [short_eq hf hi, Finset.sum_union (tokens_disjoint F i)]
  have hs : ∀ s ∈ tokens F i, incidence s = 2 := by
    intro s hm
    unfold tokens at hm
    split at hm
    · rcases Finset.mem_insert.mp hm with h|h
      · subst s; simp [incidence]
      · rw [Finset.mem_singleton.mp h]; simp [incidence, edge]
    · rw [Finset.mem_singleton.mp hm]; simp [incidence]
  have he : ∀ s ∈ (neighbors F i).image (edge i), incidence s = 1 := by
    intro s hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
    have hne := (mem_neighbors.mp hj).1.symm
    have hcard : (edge i j).toFinset.card = 2 := by
      simp [edge, Finset.card_pair hne]
    simp [incidence, hcard]
  rw [Finset.sum_congr rfl hs, Finset.sum_congr rfl he]
  simp [Finset.sum_const, tokens_eq_card, Finset.card_image_of_injective _ (edge_inj i),
    Nat.mul_comm]

/-- Count the two incidences attached to each canonical singleton or pair. -/
theorem degree_bound (hf : Hereditary F) :
    ∑ i ∈ vertices F, (2 * cost F i + (neighbors F i).card) ≤ 2 * (lowLevels F).card := by
  calc
    _ = ∑ i ∈ vertices F, ∑ s ∈ lowLevels F,
        (if i ∈ s then incidence s else 0) :=
      Finset.sum_congr rfl (fun _ hi => (local_sum hf hi).symm)
    _ = ∑ s ∈ lowLevels F, ∑ i ∈ vertices F,
        (if i ∈ s then incidence s else 0) := Finset.sum_comm
    _ ≤ ∑ _ ∈ lowLevels F, 2 := by
      apply Finset.sum_le_sum
      intro s hs
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hs' := (Finset.mem_filter.mp hs).2.2
      have hm : ((vertices F).filter (· ∈ s)).card ≤ s.toFinset.card :=
        Finset.card_le_card (fun _ h => Multiset.mem_toFinset.mpr (Finset.mem_filter.mp h).2)
      have hb := s.toFinset_card_le
      unfold incidence
      split <;> omega
    _ = _ := by simp [Nat.mul_comm]

end Green27.Clique
