import Green27.CliqueWeights

/-!
# Small families and vertex deletion

The induction starts at three positive short multisets for b = 2 and
at two for larger b. A nonisolated vertex with a nonneighbor can
be removed while retaining an edge elsewhere.
-/

namespace Green27.Clique
variable {ι : Type*} [DecidableEq ι] {F : Finset (Multiset ι)} {i j k : ι} {b : ℕ}

theorem threshold_limits (b : ℕ) : 2 ≤ threshold b ∧ threshold b ≤ 3 := by
  unfold threshold
  split <;> omega

theorem vertex_of_low_pos (h : 0 < (lowLevels F).card) : (vertices F).Nonempty := by
  obtain ⟨s, hs⟩ := Finset.card_pos.mp h
  obtain ⟨hs', hpos, hle⟩ := Finset.mem_filter.mp hs
  rcases show s.card = 1 ∨ s.card = 2 by omega with he|he
  · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.mp he
    exact ⟨i,mem_vertices.mpr ⟨_,hs',by simp⟩⟩
  · obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp he
    exact ⟨i,mem_vertices.mpr ⟨_,hs',by simp⟩⟩

theorem low_pos_of_vertex (hf : Hereditary F) (hi : i ∈ vertices F) :
    0 < (lowLevels F).card := by
  rw [delete_cost hf hi]
  have := cost_cases F i
  omega

theorem retained (hf : Hereditary F) (hi : i ∈ vertices F) (hne : i ≠ j) :
    i ∈ vertices (avoid F j) :=
  mem_vertices.mpr ⟨{i}, Finset.mem_filter.mpr ⟨singleton_mem hf hi, by simp [hne.symm]⟩,
    by simp⟩

theorem retained_edge (h : j ∈ neighbors F i) (hi : i ≠ k) (hj : j ≠ k) :
    j ∈ neighbors (avoid F k) i :=
  mem_neighbors.mpr ⟨(mem_neighbors.mp h).1, Finset.mem_filter.mpr
    ⟨(mem_neighbors.mp h).2, by simp [hi.symm,hj.symm]⟩⟩

theorem edge_size (hf : Hereditary F) (h : j ∈ neighbors F i) :
    3 ≤ (lowLevels F).card := by
  have hi := neighbors_subset F _ (neighbor_symm h)
  have hj := retained hf (neighbors_subset F _ h) (mem_neighbors.mp h).1
  have hs := low_pos_of_vertex (avoid_hereditary hf i) hj
  have hn := Finset.card_pos.mpr (show (neighbors F i).Nonempty from ⟨j,h⟩)
  have hc := cost_cases F i
  rw [delete_cost hf hi]
  omega

theorem short_if_simple (hf : Hereditary F) (hl : (lowLevels F).card ≤ 3)
    (hs : ∀ i, ({i,i} : Multiset ι) ∉ F) {s : Multiset ι} (hm : s ∈ F) : s.card ≤ 2 := by
  have hn : s.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro i
    by_contra! hh
    have hh' : 2 ≤ s.count i := hh
    have := hf _ hm _ (Multiset.le_count_iff_replicate_le.mp hh')
    exact hs i (by simpa [Multiset.replicate_succ] using this)
  by_contra! hlong
  obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
  have hvi := mem_vertices.mpr ⟨s,hm,hi⟩
  have hsub : s.toFinset ⊆ insert i (neighbors F i) := by
    intro j hj
    by_cases hji : j = i
    · exact Finset.mem_insert.mpr (.inl hji)
    · exact Finset.mem_insert.mpr (.inr (mem_neighbors.mpr
        ⟨hji,pair_mem hf hm hi (Multiset.mem_toFinset.mp hj) hji⟩))
  have hncard := (Finset.card_le_card hsub).trans (Finset.card_insert_le i _)
  rw [Multiset.toFinset_card_of_nodup hn] at hncard
  have hpos : 0 < (neighbors F i).card := by omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
  have hr := retained hf (neighbors_subset F _ hj) (mem_neighbors.mp hj).1
  have hlow := low_pos_of_vertex (avoid_hereditary hf i) hr
  rw [delete_cost hf hvi, cost_one.mpr (hs i)] at hl
  omega

theorem small_family (hb : 2 ≤ b) (hf : Hereditary F) (hc : Bounded b F)
    (hl : (lowLevels F).card = threshold b) :
    F.card ≤ if b = 2 then 4 else b := by
  by_cases hs : ∀ i, ({i,i} : Multiset ι) ∉ F
  · have hsub : F ⊆ insert 0 (lowLevels F) := by
      intro s hm
      by_cases h0 : s = 0
      · exact Finset.mem_insert.mpr (.inl h0)
      have hp : s.card ≠ 0 := fun h => h0 (Multiset.card_eq_zero.mp h)
      exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
        ⟨hm,by omega,short_if_simple hf (hl.le.trans (threshold_limits b).2) hs hm⟩))
    have hd := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 _)
    unfold threshold at hl
    split at hl <;> split <;> omega
  · push Not at hs
    obtain ⟨i,hi⟩ := hs
    have hb' : b ≠ 2 := by
      intro he
      subst b
      exact hc.no_double i hi
    have hvi : i ∈ vertices F := mem_vertices.mpr ⟨_,hi,by simp⟩
    have hv : vertices F = {i} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hvi, ?_⟩
      intro j hj
      by_contra hne
      have hlow := low_pos_of_vertex (avoid_hereditary hf i) (retained hf hj hne)
      rw [delete_cost hf hvi, cost_two.mpr hi, threshold, ite_eq_right hb'] at hl
      omega
    have h := family_bound hf hc
    rw [hv, Finset.prod_singleton, capacity, cost_two.mpr hi] at h
    simpa [hb'] using h

/-- Remove a lightest isolated vertex, if one exists. -/
theorem isolated_exists (hb : 2 ≤ b) (hf : Hereditary F) (hc : Bounded b F)
    (hl : threshold b < (lowLevels F).card)
    (h : ∃ i ∈ vertices F, neighbors F i = ∅) :
    ∃ i ∈ vertices F, neighbors F i = ∅ ∧ threshold b ≤ (lowLevels (avoid F i)).card := by
  let S := (vertices F).filter fun i => neighbors F i = ∅
  obtain ⟨i',hi',hi0⟩ := h
  have hn : S.Nonempty := ⟨i',Finset.mem_filter.mpr ⟨hi',hi0⟩⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (cost F) hn
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hi
  refine ⟨i, hm, he, ?_⟩
  rw [delete_cost hf hm, he, Finset.card_empty] at hl
  rcases cost_cases F i with hc1|hc2
  · omega
  have hb' : b ≠ 2 := by
    intro e
    subst b
    exact hc.no_double i (cost_two.mp hc2)
  rw [threshold, ite_eq_right hb'] at hl ⊢
  have hpos : 0 < (lowLevels (avoid F i)).card := by omega
  obtain ⟨j,hj⟩ := vertex_of_low_pos hpos
  obtain ⟨s, hs, hjs⟩ := mem_vertices.mp hj
  obtain ⟨hs', hni⟩ := Finset.mem_filter.mp hs
  have hji : j ≠ i := fun e => hni (e ▸ hjs)
  have hj' := mem_vertices.mpr ⟨s,hs',hjs⟩
  by_cases hnj : neighbors F j = ∅
  · have hcost := hmin j (Finset.mem_filter.mpr ⟨hj',hnj⟩)
    have hcj : cost F j = 2 := by have := cost_cases F j; omega
    have hcj' : cost (avoid F i) j = 2 :=
      cost_two.mpr (Finset.mem_filter.mpr ⟨cost_two.mp hcj, by simp [hji.symm]⟩)
    rw [delete_cost (avoid_hereditary hf i) hj,hcj']
    omega
  · obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr hnj
    have hki : k ≠ i := by
      intro e
      subst k
      have hm' := neighbor_symm hk
      rw [he] at hm'
      exact Finset.notMem_empty _ hm'
    exact le_trans (by decide : 2 ≤ 3)
      (edge_size (avoid_hereditary hf i) (retained_edge hk hji hki))

theorem isolated_card (hf : Hereditary F) (hc : Bounded b F) (he : neighbors F i = ∅) :
    (through F i).card ≤ capacity b F i - 1 := by
  simpa only [he,Finset.prod_empty,mul_one] using through_bound hf hc i

end Green27.Clique
