import Green27.GroupingFrozen

/-! Passage from the indices of the prepared table to a frame on
the original labels. -/

open Finset Real
open scoped Pointwise
noncomputable section

namespace Green27.Grouping
open Green27.Walk Green27.Preparation Green27.Elimination

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
  {d : First A} {t J : ℕ}

structure Layout (d : First A) (t J : ℕ) where
  I : Finset d.p.S
  names : ℕ → Finset G
  M : Finset G
  X : Finset G
  B : ℕ → Finset G
  zero : ∀ j, 0 ∈ B j
  symmetric : ∀ j, -B j = B j
  exceptional : (univ \ I).card ≤ 3*roundCut A.card
  counts : ∀ j ∈ Ico J (topLevel A.card t),
    ((names j).card:ℝ) ≤ 8081*cutoff (density (K A.card) t) j
  marked : M ⊆ A
  budget : (M.card:ℝ) ≤ (A.card:ℝ)^(0.49:ℝ)
  forms : ∀ i ∈ I, i.val ∈ X ∨
    ∃ k ∈ Ico J (topLevel A.card t), ∃ b ∈ names k,
      i.val - b ∈ offsets (early d) M (Ico J (topLevel A.card t)) (original d t) B k
  pool : Finset d.p.S
  pool_ne : pool.Nonempty
  size : ℕ
  size_pos : 0 < size
  pool_le : pool.card ≤ 3*size
  mixed : ∀ j ∈ Ico J (topLevel A.card t), ∀ w ∈ B j, w ≠ 0 →
    ∃ (i y : d.p.S) (q : ℕ) (U V : Finset d.p.S) (f : d.p.S → d.p.S) (e : d.p.S → pool),
      (w = i.val - y.val ∨ -w = i.val - y.val) ∧
      Oriented d.I d.T i V f (fun l => (e l).val) ∧ (∀ l ∈ V, f l ∈ U) ∧
      (∀ l ∈ U, l.val - y.val ∈ higher (Ico J (topLevel A.card t)) (original d t) j) ∧
      2^j ≤ q ∧ U.card*q^3 ≤ 2*t ∧ Fintype.card d.p.S*q^3 ≤ 3*(t*size) ∧
      size*2^j ≤ V.card*q^3
  source : StageSource d t J X

def Layout.targets (a : Layout d t J) : ℕ → Finset G
  | 0 => {0}
  | k+1 => if k ∈ Ico J (topLevel A.card t) then a.names k else ∅

private lemma frozen_of_rows {α : Alphabet G} {start : Frame G}
    (h : ∀ r, ∀ y ∈ A, r ≤ start.tag y →
      start.row y ∈ α.sums 13 (external 64 r) (frozen 64 r) ∧
      -start.row y ∈ α.sums 13 (external 64 r) (frozen 64 r)) :
    Frozen α (start.state A).stored 13 64 :=
  fun r => of_values (sums_zero α r)
    (fun y hy => h r y (mem_filter.mp hy).1 (mem_filter.mp hy).2)

set_option maxRecDepth 4096 in
theorem Layout.frame (a : Layout d t J) : Nonempty (Stage d t J) := by
  classical
  let H := topLevel A.card t
  let O := A.filter (fun y => d.p.f y ∉ a.I)
  have h : ∀ i ∈ a.I, ∃ b w, w ≤ H ∧ b ∈ a.targets w ∧ Record d t J a.X a.M a.B i.val b w := by
    intro i hi
    rcases a.forms i hi with hx|⟨k,hk,b,hb,he⟩
    · exact ⟨0,0,Nat.zero_le _,mem_singleton_self _,Or.inl ⟨rfl,rfl,hx⟩⟩
    · exact ⟨b,k+1,(mem_Ico.mp hk).2,by simp [targets,hk,hb],Or.inr ⟨k,hk,rfl,he⟩⟩
  choose! b w hw hb hform using h
  let x := fun y => if d.p.f y ∈ a.I then y else (d.p.f y).val
  let q := fun y => if d.p.f y ∈ a.I then b (d.p.f y) else (d.p.f y).val
  let tag := fun y => if d.p.f y ∈ a.I then w (d.p.f y) else H
  let start : Frame G := ⟨x,q,tag⟩
  refine ⟨start,O,a.targets,a.M,a.X,a.B,a.zero,filter_subset _ _,?_,?_,Subset.refl _,
    ?_,?_,a.marked,a.budget,a.pool,a.pool_ne,a.size,a.size_pos,a.pool_le,a.mixed,a.source,?_,?_⟩
  · intro y hy
    have hn := (mem_filter.mp hy).2
    simp [start,x,q,tag,hn,H]
  · intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have hi : d.p.f y ∈ a.I := by by_contra! hh; exact hn (mem_filter.mpr ⟨hy,hh⟩)
    simpa [start,x,q,tag,hi,H] using And.intro (hw _ hi) (hb _ hi)
  · have hle : O.image start.x ⊆ (univ \ a.I).image Subtype.val := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have hn := (mem_filter.mp hy).2
      exact mem_image.mpr ⟨d.p.f y,mem_sdiff.mpr ⟨mem_univ _,hn⟩,by simp [start,x,hn]⟩
    exact (card_le_card hle).trans (card_image_le.trans a.exceptional)
  · intro j
    rw [targets]
    split
    · exact a.counts _ (by assumption)
    · simp only [card_empty,Nat.cast_zero]
      unfold cutoff density
      positivity
  · intro T hz hm
    let α := alphabet d t J a.B a.X T a.zero hz
    refine frozen_of_rows (α:=α) (start:=start) ?_
    intro r y hy hr
    by_cases hi : d.p.f y ∈ a.I
    · have hr' : r ≤ w (d.p.f y) := by simpa [start,tag,hi] using hr
      simpa [start,Frame.row,x,q,hi] using
        record_cost hy (hform _ hi) hr' a.symmetric a.zero hz hm
    · simpa [start,Frame.row,x,q,hi] using sums_zero α r
  · intro T hz
    have h0 : (0:G) ∈ 13 • (early d + T) :=
      zero_mem_nsmul (by simpa using add_mem_add (early_zero d) hz)
    apply of_values h0
    intro y hy
    by_cases hi : d.p.f y ∈ a.I
    · simpa [start,Frame.off,x,hi] using h0
    · have he : early d ⊆ 13 • (early d + T) := by
        have h : early d ⊆ 13 • early d := (one_nsmul _).symm.le.trans
          (nsmul_subset_nsmul (Subset.refl _) (early_zero d) (by decide))
        exact h.trans (nsmul_subset_nsmul_left (subset_add_left _ hz))
      obtain ⟨h₁,h₂⟩ := first_offset d hy
      simpa [start,Frame.off,x,hi] using And.intro (he h₁) (he h₂)

theorem Parts.layout {r : ℕ} (h : Parts A (early d) d.I Subtype.val d.T
    (Ico J (topLevel A.card t)) (original d t) J t r (density (K A.card) t)
    ((A.card:ℝ)^(0.49:ℝ))) (hr : 0 < r)
    (he : (univ \ d.I).card ≤ 3*roundCut A.card) :
    Nonempty (Stage d t J) := by
  let a : Layout d t J := ⟨d.I,h.names,h.marks,h.X ∪ h.Y,h.B,h.zero,h.symmetric,he,
    fun j hj => by rw [cutoff,← mul_assoc]; exact h.count j hj,
    h.marked,h.marks_bound,h.forms,h.pool,h.pool_ne,r,hr,h.pool_le,h.mixed,
    .direct h.X h.Y rfl h.direct⟩
  exact a.frame

end Green27.Grouping
