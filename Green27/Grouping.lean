import Green27.Frequency

/-!
Selection and subdivision in Sections 5.1 and 5.4. The same disjoint-neighborhood
argument applies to ordinary letters and to weighted groups.
-/

open Finset
open scoped Pointwise

namespace Green27.Grouping

variable {L P : Type*} [DecidableEq L] [DecidableEq P]

/-- Each input meets a center, and the sum of the weights of the chosen
neighborhoods is at most the total weight of the alphabet. -/
theorem centers (I : Finset L) (A : Finset P) (N : L → Finset P) (w : P → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hw : ∀ a ∈ A, 0 ≤ w a)
    (hN : ∀ i ∈ I, N i ⊆ A) (hm : ∀ i ∈ I, δ ≤ ∑ a ∈ N i, w a) :
    ∃ C ⊆ I, (C.card : ℝ) ≤ (∑ a ∈ A, w a) / δ ∧
      ∀ i ∈ I, ∃ c ∈ C, ∃ a ∈ N i, a ∈ N c := by
  classical
  let S := I.powerset.filter fun (s : Finset L) => (s : Set L).PairwiseDisjoint N
  have hs : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨C, hC, hmax⟩ := S.exists_max_image Finset.card hs
  obtain ⟨hc, hd⟩ := mem_filter.mp hC
  have hci := mem_powerset.mp hc
  refine ⟨C, hci, ?_, ?_⟩
  · rw [le_div_iff₀ hδ]
    calc
      _ = ∑ _ ∈ C, δ := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ C, ∑ a ∈ N i, w a := sum_le_sum fun i hi => hm i (hci hi)
      _ = ∑ a ∈ C.biUnion N, w a := (sum_biUnion hd).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun a ha _ => hw a ha)
        intro a ha
        obtain ⟨i,hi,hai⟩ := mem_biUnion.mp ha
        exact hN i (hci hi) hai
  · intro i hi
    by_cases he : i ∈ C
    · have hn : (N i).Nonempty := by
        by_contra hn
        have h := hm i hi
        rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at h
        exact hδ.not_ge h
      obtain ⟨a, ha⟩ := hn
      exact ⟨i,he,a,ha,ha⟩
    · by_contra! hn
      have hiC : insert i C ∈ S := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hci), ?_⟩
        rw [coe_insert]
        exact hd.insert fun j hj _ => disjoint_left.mpr (fun a ha => hn j hj a ha)
      have h := hmax _ hiC
      rw [card_insert_of_notMem he] at h
      omega

/-- Each part is contained in a single fiber of the center assignment.
A full part is charged to its members. A short part removes its center. -/
theorem subdivide (I C : Finset L) (R : L → L → Prop) (b : ℕ) (hb : 0 < b)
    (h : ∀ i ∈ I, ∃ c ∈ C, R i c) :
    ∃ U : Finset (Finset L), U.biUnion id = I ∧ (↑U : Set (Finset L)).PairwiseDisjoint id ∧
      (∀ B ∈ U, B.Nonempty ∧ B.card ≤ b ∧ ∃ c ∈ C, ∀ i ∈ B, R i c) ∧
      U.card * b ≤ C.card*b + I.card := by
  classical
  induction I using Finset.strongInductionOn generalizing C with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact ⟨∅, by simp⟩
    obtain ⟨c,hc,hic⟩ := h i hi
    let S := I.filter fun j => R j c
    have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hic⟩⟩
    obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq (min_le_right b S.card)
    have hb' : B.Nonempty := card_pos.mp (hcard.symm ▸ lt_min hb (card_pos.mpr hs))
    have hbi : B ⊆ I := hB.trans (filter_subset _ _)
    let C' := if S.card ≤ b then C.erase c else C
    have hc' : C' ⊆ C := by unfold C'; split; exact erase_subset _ _; exact Subset.refl _
    have h' : ∀ j ∈ I \ B, ∃ a ∈ C', R j a := by
      intro j hj
      obtain ⟨hj,hjb⟩ := mem_sdiff.mp hj
      obtain ⟨a,ha,hja⟩ := h j hj
      refine ⟨a,?_,hja⟩
      unfold C'
      split
      · rename_i hle
        have hbe : B = S := eq_of_subset_of_card_le hB (by rw [hcard,min_eq_right hle])
        refine mem_erase.mpr ⟨?_,ha⟩
        rintro rfl
        exact hjb (hbe.symm ▸ (show j ∈ S from mem_filter.mpr ⟨hj,hja⟩))
      · exact ha
    obtain ⟨U,hu,hd,hp,ht⟩ := ih _ (sdiff_ssubset hbi hb') C' h'
    refine ⟨insert B U, ?_, ?_, ?_, ?_⟩
    · rw [biUnion_insert, hu]
      exact union_sdiff_of_subset hbi
    · rw [coe_insert]
      apply hd.insert
      intro A hA _
      apply disjoint_left.mpr
      intro j hj hj'
      have hm : j ∈ U.biUnion id := mem_biUnion.mpr ⟨A,hA,hj'⟩
      rw [hu] at hm
      exact (mem_sdiff.mp hm).2 hj
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact ⟨hb', hcard.le.trans (min_le_left _ _), c, hc,
          fun j hj => (mem_filter.mp (hB hj)).2⟩
      · obtain ⟨hne,hle,a,ha,hj⟩ := hp _ hA
        exact ⟨hne,hle,a,hc' ha,hj⟩
    · apply le_trans (Nat.mul_le_mul_right _ (card_insert_le B U))
      rw [Nat.add_mul, one_mul]
      rw [card_sdiff_of_subset hbi] at ht
      have hbI := card_le_card hbi
      unfold C' at ht
      split at ht
      · rename_i hle
        have hcc : (C.erase c).card*b + b = C.card*b := by
          rw [← Nat.succ_mul, card_erase_of_mem hc, Nat.succ_eq_add_one, Nat.sub_add_cancel (card_pos.mpr ⟨c,hc⟩)]
        omega
      · rename_i hle
        rw [min_eq_left (le_of_not_ge hle)] at hcard
        omega

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

structure Blocks (x : L → G) (F : Finset G) (I : Finset L) (b : ℕ)
    (U : Finset (Finset L)) : Prop where
  cover : U.biUnion id = I
  disjoint : (↑U : Set (Finset L)).PairwiseDisjoint id
  positive : ∀ B ∈ U, B.Nonempty
  size : ∀ B ∈ U, B.card ≤ b
  differences : ∀ B ∈ U, ∀ i ∈ B, ∀ j ∈ B, x i - x j ∈ 4 • F

theorem partition (I : Finset L) (A : Finset P) (N : L → Finset P) (w : P → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hw : ∀ a ∈ A, 0 ≤ w a)
    (hN : ∀ i ∈ I, N i ⊆ A) (hm : ∀ i ∈ I, δ ≤ ∑ a ∈ N i, w a)
    (x : L → G) (y : P → G) (F : Finset G)
    (hF : ∀ i ∈ I, ∀ a ∈ N i, x i - y a ∈ F ∧ y a - x i ∈ F)
    (b : ℕ) (hb : 0 < b) :
    ∃ U : Finset (Finset L), Blocks x F I b U ∧
      (U.card : ℝ) ≤ (∑ a ∈ A, w a) / δ + I.card / (b : ℝ) := by
  obtain ⟨C,hci,hc,h⟩ := centers I A N w δ hδ hw hN hm
  obtain ⟨U,hu,hd,hp,he⟩ := subdivide I C (fun i c => ∃ a ∈ N i, a ∈ N c) b hb h
  refine ⟨U, ⟨hu,hd,fun B hB => (hp B hB).1,fun B hB => (hp B hB).2.1,?_⟩,?_⟩
  · intro B hB i hi j hj
    obtain ⟨c,hc',h₀⟩ := (hp B hB).2.2
    have hbi : B ⊆ I := by
      intro z hz
      rw [← hu]
      exact mem_biUnion.mpr ⟨B,hB,hz⟩
    obtain ⟨a,ha,ha'⟩ := h₀ i hi
    obtain ⟨d,hd,hd'⟩ := h₀ j hj
    have eq : x i - x j =
        ((x i - y a) + (y a - x c)) + ((x c - y d) + (y d - x j)) := by abel
    rw [eq, show (4:ℕ) = 2+2 by decide, add_nsmul, two_nsmul]
    exact add_mem_add (add_mem_add (hF i (hbi hi) a ha).1 (hF c (hci hc') a ha').2)
      (add_mem_add (hF c (hci hc') d hd').1 (hF j (hbi hj) d hd).2)
  · apply le_trans (b := (C.card : ℝ) + I.card / (b : ℝ)) _ (add_le_add hc le_rfl)
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < (b : ℝ)), sub_mul]
    have hh : (U.card : ℝ) * b ≤ C.card * (b : ℝ) + I.card := by exact_mod_cast he
    linarith

theorem Blocks.representatives {x : L → G} {F : Finset G} {I : Finset L} {b : ℕ}
    {U : Finset (Finset L)} (h : Blocks x F I b U) :
    ∃ Q ⊆ I, Q.card ≤ U.card ∧ I.image x ⊆ Q.image x + 4 • F := by
  classical
  let f : ↥U → L := fun B => (h.positive B.val B.property).choose
  have hf : ∀ B : ↥U, f B ∈ B.val := fun B => (h.positive B.val B.property).choose_spec
  let Q := U.attach.image f
  refine ⟨Q,?_,?_,?_⟩
  · intro i hi
    rw [← h.cover]
    obtain ⟨B, _, rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨B.val,B.property,hf B⟩
  · exact card_image_le.trans card_attach.le
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rw [← h.cover] at hi
    obtain ⟨B,hB,hbi⟩ := mem_biUnion.mp hi
    let j := f ⟨B,hB⟩
    have hj : j ∈ B := hf ⟨B,hB⟩
    have hq : j ∈ Q := mem_image_of_mem f (mem_attach U ⟨B,hB⟩)
    exact mem_add.mpr ⟨_,mem_image_of_mem _ hq,_,h.differences B hB i hbi j hj, by abel⟩

end Green27.Grouping

