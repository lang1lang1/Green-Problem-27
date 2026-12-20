import Green27.Preparation
import Green27.Merging

/-! Bounded output frequencies by selecting marks on the first list. -/

open Finset
open scoped Pointwise
namespace Green27.Preparation
open Walk
variable {L G : Type*} [DecidableEq L] [AddCommGroup G] [DecidableEq G]

def edge (x : L → G) (R : Finset G) (M : Finset L) (i j : L) : Prop :=
  ∃ a ∈ insert 0 (M.image x), ∃ b ∈ insert 0 (M.image x), x i - x j - (a-b) ∈ R

omit [DecidableEq L] in
private lemma edge_mono {x : L → G} {R : Finset G} {M N : Finset L} (h : M ⊆ N) {i j : L}
    (e : edge x R M i j) : edge x R N i j := by
  obtain ⟨a,ha,b,hb,hr⟩ := e
  have he : insert 0 (M.image x) ⊆ insert 0 (N.image x) := insert_subset_insert _ (image_mono _ h)
  exact ⟨a,he ha,b,he hb,hr⟩

omit [DecidableEq L] in
lemma edge_symm {x : L → G} {R : Finset G} (hr : -R = R) (M : Finset L) (i j : L)
    (e : edge x R M i j) : edge x R M j i := by
  obtain ⟨a,ha,b,hb,he⟩ := e
  refine ⟨b,hb,a,ha,?_⟩
  have h := neg_mem_neg he
  rw [hr] at h
  convert h using 1
  abel

noncomputable def covered (I : Finset L) (x : L → G) (R : Finset G) (M : Finset L) : Finset L := by
  classical
  exact I.filter fun i => ∃ j, j ≠ i ∧ edge x R M i j

omit [DecidableEq L] in
lemma covered_iff {I M : Finset L} {x : L → G} {R : Finset G} {i : L} :
    i ∈ covered I x R M ↔ i ∈ I ∧ ∃ j, j ≠ i ∧ edge x R M i j := by
  classical
  exact mem_filter

omit [DecidableEq L] in
lemma covered_subset (I : Finset L) (x : L → G) (R : Finset G) (M : Finset L) :
    covered I x R M ⊆ I := fun _ hi => (covered_iff.mp hi).1

variable {I : Finset L} {T : Table L} {x : L → G} {R : Finset G}

private lemma new_edges (ht : TableBounds I x T R)
    (hd : ∀ i ∈ I, ∀ j ∈ I.erase i, s(T i j true,T i j false) ≠ s(i,j))
    (M : Finset L) {i : L} (hi : i ∈ I \ covered I x R M) (u : L) :
    partners (I \ covered I x R M) T i u ⊆ covered I x R (insert u (insert i M)) := by
  intro j hj
  obtain ⟨hji,ho⟩ := mem_filter.mp hj
  have hi' := (mem_sdiff.mp hi).1
  have hj' := (mem_sdiff.mp (mem_erase.mp hji).2).1
  have hjI := mem_erase.mpr ⟨(mem_erase.mp hji).1,hj'⟩
  have he := ht.equation i hi' j hjI
  have hn := hd i hi' j hjI
  obtain ⟨v,hv,hn'⟩ : ∃ v, x i + x j - (x u + x v) ∈ R ∧ s(u,v) ≠ s(i,j) := by
    rcases ho with hu|hu
    · rw [hu] at he hn
      exact ⟨_,he,hn⟩
    · rw [hu,add_comm (x (T i j true))] at he
      rw [hu,Sym2.eq_swap] at hn
      exact ⟨_,he,hn⟩
  have hvj : v ≠ j := by
    rintro rfl
    have hui : u ≠ i := by rintro rfl; exact hn' rfl
    apply (mem_sdiff.mp hi).2
    refine covered_iff.mpr ⟨hi',u,hui,0,mem_insert_self _ _,0,mem_insert_self _ _,?_⟩
    convert hv using 1
    abel
  refine covered_iff.mpr ⟨hj',v,hvj,x u,mem_insert_of_mem (mem_image_of_mem _ (mem_insert_self _ _)),
    x i,mem_insert_of_mem (mem_image_of_mem _ (mem_insert_of_mem (mem_insert_self _ _))),?_⟩
  convert hv using 1
  abel

/-- Maximize the number of covered inputs among all selections with the
required cost per covered vertex. A frequent output would improve this maximum. -/
theorem thin [Fintype L] (ht : TableBounds I x T R)
    (hd : ∀ i ∈ I, ∀ j ∈ I.erase i, s(T i j true,T i j false) ≠ s(i,j)) (D : ℕ) (hD : 0 < D) :
    ∃ M : Finset L, D*M.card ≤ 2*(covered I x R M).card ∧
      ∀ i ∈ I \ covered I x R M, ∀ u, (partners (I \ covered I x R M) T i u).card < D := by
  classical
  let C := covered I x R
  let S := univ.filter fun M : Finset L => D*M.card ≤ 2*(C M).card
  have he : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨M,hM,hmax⟩ := S.exists_max_image (fun M => (C M).card) he
  have hm := (mem_filter.mp hM).2
  refine ⟨M,hm,?_⟩
  intro i hi u
  by_contra! hn
  let N := insert u (insert i M)
  let J := partners (I \ C M) T i u
  have hmN : M ⊆ N := (subset_insert _ _).trans (subset_insert _ _)
  have hC : C M ⊆ C N := by
    intro j hj
    obtain ⟨hj,k,hk,h⟩ := covered_iff.mp hj
    exact covered_iff.mpr ⟨hj,k,hk,edge_mono hmN h⟩
  have hjN : J ⊆ C N := new_edges ht hd M hi u
  have hdj : Disjoint (C M) J := disjoint_left.mpr (fun _ hc hj =>
    (mem_sdiff.mp (mem_erase.mp (mem_filter.mp hj).1).2).2 hc)
  have hgain := card_le_card (union_subset hC hjN)
  rw [card_union_of_disjoint hdj] at hgain
  have hcard : N.card ≤ M.card + 2 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le i M))
  have hcost := Nat.mul_le_mul_left D hcard
  rw [Nat.mul_add] at hcost
  change D ≤ J.card at hn
  have hn' : N ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  exact (hmax N hn').not_gt (by omega)

/-- A single round either prepares the table or removes many active
vertices with at most four marks per D eliminations. -/
theorem prepare_round [Fintype L] (ht : TableBounds I x T R) (hr : -R = R)
    (hd : ∀ i ∈ I, ∀ j ∈ I.erase i, s(T i j true,T i j false) ≠ s(i,j))
    (D U : ℕ) (hD : 0 < D) :
    (∃ A ⊆ I, I.card < A.card + U ∧ ∀ i ∈ A, ∀ u, (partners A T i u).card < D) ∨
    (∃ B ⊆ I, ∃ M : Finset L, U ≤ 2*B.card ∧ D*M.card ≤ 4*B.card ∧
      ∀ i ∈ B, ∃ j ∉ B, edge x R M i j) := by
  obtain ⟨M,hm,hp⟩ := thin ht hd D hD
  have hsub := covered_subset I x R M
  by_cases h : (covered I x R M).card < U
  · left
    exact ⟨_,sdiff_subset,by rw [card_sdiff_of_subset hsub]; omega,hp⟩
  right
  obtain ⟨B,hB,hb,he⟩ := merging_from_covered I (covered I x R M) (edge x R M)
    (fun i => ∃ j ∉ I, edge x R M i j) hsub (edge_symm hr M) (by
      intro i hi
      obtain ⟨_,j,hj,he⟩ := covered_iff.mp hi
      by_cases hj' : j ∈ I
      · exact .inr ⟨j,hj',hj,he⟩
      · exact .inl ⟨j,hj',he⟩)
  refine ⟨B,hB,M,by omega,by omega,?_⟩
  intro i hi
  rcases he i hi with ⟨j,hj,he⟩|⟨j,_,hj,he⟩
  · exact ⟨j,fun h => hj (hB h),he⟩
  · exact ⟨j,hj,he⟩

end Green27.Preparation
