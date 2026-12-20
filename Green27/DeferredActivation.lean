import Green27.DeferredPass

/-! Activation of a new level. The candidate set consists of the
previously active representatives, the large roots and the newly
activated free representatives. -/

namespace Green27.Elimination
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A V O W : Finset G} {a : Frame G} {Z F : ℕ → Finset G}
variable {k H j : ℕ}

def large (O : Finset G) (a : Frame G) (k : ℕ) :=
  (O.image a.x).filter fun i => k ≤ (block O a i).card

omit [AddCommGroup G] in
theorem large_count (O : Finset G) (a : Frame G) (k : ℕ) :
    (large O a k).card*k ≤ O.card := by
  calc
    _ = ∑ _ ∈ large O a k, k := by simp
    _ ≤ ∑ i ∈ large O a k, (block O a i).card :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ _ := by
      unfold block
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

omit [AddCommGroup G] in
theorem large_le (a : Frame G) (hk : 0 < k) (hn : A.card ≤ k^2) (ho : O ⊆ A) :
    (large O a k).card ≤ k := by
  apply Nat.le_of_mul_le_mul_right _ hk
  exact (large_count O a k).trans ((card_le_card ho).trans (hn.trans_eq (sq k)))

def below (F : ℕ → Finset G) (j t : ℕ) := if t ≤ j then F t else ∅

def promote (a : Frame G) (H j : ℕ) : Frame G :=
  ⟨fun y => if a.tag y = j+1 then a.q y else a.x y,
   a.q, fun y => if a.tag y = j+1 then H else a.tag y⟩

def opened (A O : Finset G) (a : Frame G) (j : ℕ) :=
  O ∪ A.filter fun y => a.tag y = j+1

def candidates (V O : Finset G) (a : Frame G) (k : ℕ) (F : ℕ → Finset G) (j : ℕ) :=
  V ∪ large O a k ∪ F (j+1)

def entry (A V O : Finset G) (a : Frame G) (k H : ℕ) (F : ℕ → Finset G) (j : ℕ) :=
  active (candidates V O a k F j) (opened A O a j) k (promote a H j)

omit [AddCommGroup G] in
lemma entry_card (A V O : Finset G) (a : Frame G) (k H : ℕ) (F : ℕ → Finset G) (j : ℕ) :
    (entry A V O a k H F j).card ≤ V.card + (large O a k).card + (F (j+1)).card :=
  (card_filter_le _ _).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

omit [DecidableEq G] in
lemma promote_activate (A : Finset G) (a : Frame G) (H j : ℕ) :
    Activate A a (promote a H j) j := by
  constructor
  · intro y _
    by_cases h : a.tag y = j+1
    · exact .inr ⟨h.ge,by simp [promote,h]⟩
    exact .inl (by simp [promote,h])
  · intro y _
    by_cases h : a.tag y = j+1
    · exact .inl (by simp [Frame.row,promote,h])
    exact .inr (by simp [Frame.row,promote,h])

omit [AddCommGroup G] in
lemma Ready.promote (h : Ready A V O (below F (j+1)) k H a) :
    Ready A (entry A V O a k H F j) (opened A O a j) (below F j) k H (promote a H j) := by
  refine ⟨union_subset h.sub (filter_subset _ _),active_small _ _ _ _,?_,?_⟩
  · intro y hy
    have ht (hx : (Elimination.promote a H j).x y ∈ candidates V O a k F j)
        (ho : y ∈ opened A O a j) (he : (Elimination.promote a H j).x y = a.q y)
        (hh : (Elimination.promote a H j).tag y = H) :
        assigned (opened A O a j) (entry A V O a k H F j) (below F j) k H
          (Elimination.promote a H j) y :=
      .inr ⟨ho,he.symm,hh,active_or_big ho (.inl hx)⟩
    rcases h.targets y hy with hf | ⟨ho,hq,hh,hv⟩
    · unfold below at hf
      split at hf
      · rename_i hle
        by_cases he : a.tag y = j+1
        · apply ht _ (mem_union_right _ (mem_filter.mpr ⟨hy,he⟩))
            (by simp [Elimination.promote,he]) (by simp [Elimination.promote,he])
          rw [show (Elimination.promote a H j).x y = a.q y by simp [Elimination.promote,he]]
          rw [he] at hf
          exact mem_union_right _ hf
        exact .inl (by simpa [below,Elimination.promote,he,show a.tag y ≤ j by omega] using hf)
      · simp at hf
    · have he : (Elimination.promote a H j).x y = a.x y := by simp [Elimination.promote,hq]
      apply ht _ (mem_union_left _ ho) (he.trans hq.symm)
        (by simp [Elimination.promote,hh])
      rw [he]
      apply mem_union_left
      exact mem_union.mpr (hv.imp_right fun hbig =>
        mem_filter.mpr ⟨mem_image_of_mem _ ho,hbig⟩)
  · intro y hy ho
    have he : a.tag y ≠ j+1 := fun ht => ho (mem_union_right _ (mem_filter.mpr ⟨hy,ht⟩))
    simpa [Elimination.promote,he] using h.fixed _ hy (fun h => ho (mem_union_left _ h))

lemma Stage.promote (s : Stage A V O W Z a) (h : Ready A V O (below F (j+1)) k H a)
    (hw : ∀ t, F t ⊆ W) :
    Stage A (entry A V O a k H F j) (opened A O a j) W Z (promote a H j) := by
  have hq (y : G) (hy : y ∈ A) : a.q y ∈ W := by
    rcases h.targets y hy with hf | ⟨ho,hq,_,_⟩
    · unfold below at hf
      split at hf
      · exact hw _ hf
      · simp at hf
    · exact hq.symm ▸ s.named _ ho
  refine ⟨h.promote.sub,?_,fun y hy _ => hq y hy,?_,s.zero,s.symm⟩
  · intro y hy
    by_cases he : a.tag y = j+1
    · simpa [Elimination.promote,he] using hq _ (h.promote.sub hy)
    have ho := (mem_union.mp hy).resolve_right (fun hz => he (mem_filter.mp hz).2)
    simpa [Elimination.promote,he] using s.named _ ho
  · intro y hy ho
    have he : a.tag y ≠ j+1 := fun ht => ho (mem_union_right _ (mem_filter.mpr ⟨hy,ht⟩))
    simpa [Elimination.promote,he] using s.frozen _ hy (fun h => ho (mem_union_left _ h))

lemma entry_subset (s : Stage A V O W Z a) (h : Ready A V O (below F (j+1)) k H a)
    (hw : ∀ t, F t ⊆ W) : entry A V O a k H F j ⊆ W := by
  intro i hi
  rcases mem_union.mp (mem_filter.mp hi).1 with h₁ | h₂
  · rcases mem_union.mp h₁ with hv | hl
    · obtain ⟨y,hy⟩ := (h.small ⟨i,hv⟩).1
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      change a.x y = i at he
      exact he ▸ s.named _ hy
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hl).1
      exact s.named _ hy
  exact hw _ h₂

end
end Green27.Elimination
