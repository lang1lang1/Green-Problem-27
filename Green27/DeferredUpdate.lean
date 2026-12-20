import Green27.DeferredRound

/-! Realizing a selection of disjoint attachments as an update of all
original labels. Each eliminated block makes a single common choice. -/

namespace Green27.Elimination
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A V O W P : Finset G} {a : Frame G} {Z : ℕ → Finset G}
variable {L : Finset V}

/-- A receiving block is outside the eliminated set. When no ordinary
block receives i, the representative i stays in place as a new root. -/
def Transfer (A V O : Finset G) (Z : ℕ → Finset G) (a : Frame G)
    (P : Finset G) (L : Finset V) (i x q : G) (t : ℕ) :=
  (∃ y ∈ O, a.x y ∉ L.image Subtype.val ∧ x = a.x y ∧ q = a.q y ∧ t = a.tag y ∧
    i-x ∈ edges A a P) ∨
  (∃ y ∈ A, y ∉ O ∧ x = i ∧ q = a.q y ∧ t = a.tag y ∧
    ∀ j ≤ t, x-q ∈ 2 • Z j + edges A a P)

lemma transfer_choice
    (hb : ∀ i : V, (block O a i.val).Nonempty)
    (ht : ∀ i ∈ L, finish A V O Z a P i ∨ ∃ j ∉ L, link A V a P i j)
    (i : G) (hi : i ∈ L.image Subtype.val) :
    ∃ x q t, Transfer A V O Z a P L i x q t := by
  obtain ⟨i,hL,rfl⟩ := mem_image.mp hi
  rcases ht i hL with (⟨y,hy,hv,hd⟩|⟨y,hy,ho,hr⟩)|⟨j,hj,hl⟩
  · refine ⟨_,_,_,.inl ⟨y,hy,?_,rfl,rfl,rfl,hd⟩⟩
    intro he
    obtain ⟨k,_,he⟩ := mem_image.mp he
    exact hv (he ▸ k.property)
  · exact ⟨_,_,_,.inr ⟨y,hy,ho,rfl,rfl,rfl,hr⟩⟩
  · obtain ⟨y,hy⟩ := hb j
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    refine ⟨_,_,_,.inl ⟨y,hy,?_,he.symm,rfl,rfl,hl⟩⟩
    intro hw
    obtain ⟨k,hk,he'⟩ := mem_image.mp hw
    exact hj ((show k = j from Subtype.ext (he'.trans he)) ▸ hk)

def formulas (A : Finset G) (a : Frame G) (Z : ℕ → Finset G) (P : Finset G) (t : ℕ) :=
  (a.state A).stored t ∪ (2 • Z t + 4 • (a.state A).ordinary + 2 • P)

lemma formulas.neg {t : ℕ} {z : G} (hZ : -Z t = Z t) (hP : -P = P)
    (h : z ∈ formulas A a Z P t) : -z ∈ formulas A a Z P t := by
  rcases mem_union.mp h with ho | hn
  · have hneg : -(a.state A).stored t = (a.state A).stored t := neg_values _ _
    exact mem_union_left _ (hneg ▸ neg_mem_neg ho)
  · have hneg : -(a.state A).ordinary = (a.state A).ordinary := neg_values _ _
    have he := neg_mem_neg hn
    rw [neg_add,neg_add,← neg_nsmul,← neg_nsmul,← neg_nsmul,hneg,hZ,hP] at he
    exact mem_union_right _ he

lemma Transfer.ok {i x q : G} {t : ℕ} (h : Transfer A V O Z a P L i x q t)
    (s : Stage A V O W Z a) (h0 : 0 ∈ P) (hi : i ∈ W) :
    x ∈ W ∧ i-x ∈ edges A a P ∧ ∀ j ≤ t, x-q ∈ formulas A a Z P j := by
  rcases h with ⟨y,hy,_,rfl,rfl,rfl,hd⟩ | ⟨y,_,_,rfl,rfl,rfl,ht⟩
  · refine ⟨s.named _ hy,hd,?_⟩
    intro j hj
    exact mem_union_left _ (in_values (A:=A.filter fun z => j ≤ a.tag z) a.row
      (mem_filter.mpr ⟨s.sub hy,hj⟩)).1
  · refine ⟨hi,?_,?_⟩
    · simpa [edges] using add_mem_add (zero_mem_nsmul (n:=4) (a.pad A).1)
        (zero_mem_nsmul (n:=2) h0)
    · intro j hj
      apply mem_union_right
      simpa [edges,add_assoc] using ht j hj

structure Moves (A V O : Finset G) (Z : ℕ → Finset G) (a : Frame G)
    (P : Finset G) (L : Finset V) (b : Frame G) : Prop where
  keep : ∀ y, y ∉ O ∨ a.x y ∉ L.image Subtype.val →
    b.x y = a.x y ∧ b.q y = a.q y ∧ b.tag y = a.tag y
  move : ∀ i ∈ L.image Subtype.val, ∃ x q t, Transfer A V O Z a P L i x q t ∧
    ∀ y ∈ O, a.x y = i → b.x y = x ∧ b.q y = q ∧ b.tag y = t

lemma moves_of_choices
    (hb : ∀ i : V, (block O a i.val).Nonempty)
    (ht : ∀ i ∈ L, finish A V O Z a P i ∨ ∃ j ∉ L, link A V a P i j) :
    ∃ b, Moves A V O Z a P L b := by
  classical
  choose! x q t h using transfer_choice hb ht
  let active (y : G) := y ∈ O ∧ a.x y ∈ L.image Subtype.val
  let b : Frame G := ⟨fun y => if active y then x (a.x y) else a.x y,
    fun y => if active y then q (a.x y) else a.q y,
    fun y => if active y then t (a.x y) else a.tag y⟩
  refine ⟨b,?_,?_⟩
  · intro y hy
    have hna : ¬active y := fun he => hy.elim (· he.1) (· he.2)
    simp [b,hna]
  · intro i hi
    refine ⟨_,_,_,h i hi,?_⟩
    intro y hy he
    have ha : active y := ⟨hy,he.symm ▸ hi⟩
    simp [b,ha,he]

variable {b : Frame G}

lemma Moves.props (h : Moves A V O Z a P L b) (s : Stage A V O W Z a)
    (h0 : 0 ∈ P) (y : G) (hy : y ∈ A) :
    (y ∈ O → b.x y ∈ W) ∧ a.x y - b.x y ∈ edges A a P ∧
    ∀ j ≤ b.tag y, b.row y ∈ formulas A a Z P j := by
  by_cases hstay : y ∉ O ∨ a.x y ∉ L.image Subtype.val
  · obtain ⟨hx,hq,ht⟩ := h.keep y hstay
    unfold Frame.row
    rw [hx,hq,ht]
    refine ⟨s.named y,?_,?_⟩
    · simpa [edges] using add_mem_add (zero_mem_nsmul (n:=4) (a.pad A).1)
        (zero_mem_nsmul (n:=2) h0)
    · intro j hj
      exact mem_union_left _ (in_values (A:=A.filter fun z => j ≤ a.tag z) a.row
        (mem_filter.mpr ⟨hy,hj⟩)).1
  push Not at hstay
  obtain ⟨x,q,t,hr,hb⟩ := h.move _ hstay.2
  obtain ⟨hx,hq,ht⟩ := hb y hstay.1 rfl
  unfold Frame.row
  rw [hx,hq,ht]
  obtain ⟨hn,ho,hf⟩ := hr.ok s h0 (s.named y hstay.1)
  exact ⟨fun _ => hn,ho,hf⟩

lemma Moves.update (h : Moves A V O Z a P L b) (s : Stage A V O W Z a)
    (h0 : 0 ∈ P) (hs : -P = P) : Update A P Z a b := by
  constructor
  · intro y hy
    have h₁ := (h.props s h0 y hy).2.1
    have h₂ := neg_mem_neg h₁
    rw [edges_neg A a hs,neg_sub] at h₂
    have hu : edges A a P ⊆ 8 • (a.state A).ordinary + 4 • P :=
      add_subset_add (nsmul_subset_nsmul (Subset.refl _) (a.pad A).1 (by decide))
        (nsmul_subset_nsmul (Subset.refl _) h0 (by decide))
    exact ⟨hu h₁,hu h₂⟩
  · intro y hy t ht
    have hr := (h.props s h0 y hy).2.2 t ht
    exact ⟨hr,formulas.neg (s.symm t) hs hr⟩

lemma Moves.stage (h : Moves A V O Z a P L b) (s : Stage A V O W Z a)
    (h0 : 0 ∈ P) (U : Finset G) : Stage A U O W Z b := by
  refine ⟨s.sub,fun y hy => (h.props s h0 y (s.sub hy)).1 hy,?_,?_,s.zero,s.symm⟩
  · intro y hy ho
    rw [(h.keep y (.inl ho)).2.1]
    exact s.later y hy ho
  · intro y hy ho
    rw [(h.keep y (.inl ho)).2.1,(h.keep y (.inl ho)).2.2]
    exact s.frozen y hy ho

theorem Stage.update [Finite G] {k : ℕ} (s : Stage A V O W Z a)
    (ha : NoUniqueSums A) (hv : 3 ≤ V.card)
    (hb : ∀ i : V, (block O a i.val).Nonempty ∧ (block O a i.val).card < k)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac)
    {M : ℝ} (hV : (V.card:ℝ) ≤ M) (hW : (W.card:ℝ) ≤ M) :
    ∃ (S : Finset V) (T : Finset W) (L : Finset V) (b : Frame G),
      RoundSize M V.card (V.card - L.card) (S.card + T.card) ∧
      Moves A V O Z a (marks S T) L b ∧ Update A (marks S T) Z a b ∧
      Stage A (V \ L.image Subtype.val) O W Z b := by
  obtain ⟨S,T,L,hr,ht⟩ := s.round ha hv hb hp hV hW
  obtain ⟨b,hb'⟩ := moves_of_choices (fun i => (hb i).1) ht
  have h0 : 0 ∈ marks S T := mem_insert_self _ _
  exact ⟨S,T,L,b,hr,hb',hb'.update s h0 (neg_values _ _),hb'.stage s h0 _⟩

end
end Green27.Elimination
