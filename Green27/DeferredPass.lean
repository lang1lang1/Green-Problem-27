import Green27.DeferredUpdate

/-! Iteration with a fixed set of frozen labels and a lower cutoff on
the number of active blocks. -/

namespace Green27.Elimination
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A V O W P Q : Finset G} {a b : Frame G} {Z F : ℕ → Finset G}
variable {k H n : ℕ} {L : Finset V}

lemma Update.mono (h : Update A P Z a b) (hp : P ⊆ Q) : Update A Q Z a b := by
  constructor
  · intro y hy
    have he := h.edge y hy
    have hu := add_subset_add (Subset.refl (8 • (a.state A).ordinary))
      (nsmul_subset_nsmul_left (n:=4) hp)
    exact ⟨hu he.1,hu he.2⟩
  · intro y hy t ht
    have he := h.formula y hy t ht
    have hu : formulas A a Z P t ⊆ formulas A a Z Q t :=
      union_subset_union (Subset.refl _) (add_subset_add (Subset.refl _)
        (nsmul_subset_nsmul_left hp))
    exact ⟨hu he.1,hu he.2⟩

lemma Rounds.mono (h : Rounds A P Z a n b) (hp : P ⊆ Q) : Rounds A Q Z a n b := by
  induction h with
  | nil => exact .nil
  | step _ h ih => exact .step ih (h.mono hp)

lemma Rounds.prepend {c : Frame G} (h : Rounds A P Z b n c) (hu : Update A P Z a b) :
    Rounds A P Z a (n+1) c := by
  induction h with
  | nil => exact .step .nil hu
  | step _ h ih => exact .step ih h

lemma Phases.mono {p : ℕ → ℕ} (h : Phases A P a p n b) (hp : P ⊆ Q) :
    Phases A Q a p n b := by
  induction h with
  | nil => exact .nil
  | step _ h e ih => exact .step ih (h.mono hp) e

lemma Levels.mono {j : ℕ} {p : ℕ → ℕ} (h : Levels A P a p j n b) (hp : P ⊆ Q) :
    Levels A Q a p j n b := by
  induction h with
  | nil => exact .nil _
  | step _ e h ih => exact .step ih e (h.mono hp)

/-- Every non-frozen target is an ordinary representative, active
unless its block has reached size k. A root with a stored formula
keeps its old value even if it receives more members. -/
def assigned (O V : Finset G) (F : ℕ → Finset G) (k H : ℕ) (a : Frame G) (y : G) :=
  a.q y ∈ F (a.tag y) ∨
    (y ∈ O ∧ a.q y = a.x y ∧ a.tag y = H ∧
      (a.x y ∈ V ∨ k ≤ (block O a (a.x y)).card))

structure Ready (A V O : Finset G) (F : ℕ → Finset G) (k H : ℕ) (a : Frame G) : Prop where
  sub : O ⊆ A
  small : ∀ i : V, (block O a i.val).Nonempty ∧ (block O a i.val).card < k
  targets : ∀ y ∈ A, assigned O V F k H a y
  fixed : ∀ y ∈ A, y ∉ O → a.x y = y

def active (C O : Finset G) (k : ℕ) (a : Frame G) :=
  C.filter fun i => 0 < (block O a i).card ∧ (block O a i).card < k

omit [AddCommGroup G] in
lemma active_small (C O : Finset G) (k : ℕ) (a : Frame G) (i : active C O k a) :
    (block O a i.val).Nonempty ∧ (block O a i.val).card < k := by
  have h := (mem_filter.mp i.property).2
  exact ⟨card_pos.mp h.1,h.2⟩

omit [AddCommGroup G] in
lemma active_or_big {C : Finset G} {y : G} (hy : y ∈ O)
    (hb : a.x y ∈ C ∨ k ≤ (block O a (a.x y)).card) :
    a.x y ∈ active C O k a ∨ k ≤ (block O a (a.x y)).card := by
  by_cases he : (block O a (a.x y)).card < k
  · exact .inl (mem_filter.mpr ⟨hb.resolve_right (not_le.mpr he),
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩,he⟩)
  exact .inr (le_of_not_gt he)

lemma Ready.stage (h : Ready A V O F k H a) (hn : ∀ y ∈ O, a.x y ∈ W)
    (hf : ∀ y ∈ A, y ∉ O → a.q y ∈ W) : Stage A V O W (a.state A).stored a := by
  refine ⟨h.sub,hn,hf,?_,(a.pad A).2,fun _ => neg_values _ _⟩
  intro y hy ho j hj
  have hr := (in_values (A:=A.filter fun z => j ≤ a.tag z) a.row (mem_filter.mpr ⟨hy,hj⟩)).1
  simpa [Frame.state,Frame.row,h.fixed y hy ho] using hr

lemma Moves.preserves (e : Moves A V O Z a P L b) {y : G}
    (hn : a.x y ∉ L.image Subtype.val) :
    block O a (a.x y) ⊆ block O b (a.x y) := by
  intro u hu
  obtain ⟨hu,he⟩ := mem_filter.mp hu
  have hne : a.x u ∉ L.image Subtype.val := by rwa [he]
  exact mem_filter.mpr ⟨hu,(e.keep u (.inr hne)).1.trans he⟩

lemma Ready.next (h : Ready A V O F k H a) (e : Moves A V O Z a P L b) :
    Ready A (active (V \ L.image Subtype.val) O k b) O F k H b := by
  let U := V \ L.image Subtype.val
  have hinherit (y : G) (hy : y ∈ O) (z : G) (hz : z ∈ O)
      (hne : a.x z ∉ L.image Subtype.val)
      (hx : b.x y = a.x z) (hq : b.q y = a.q z) (ht : b.tag y = a.tag z) :
      assigned O (active U O k b) F k H b y := by
    rcases h.targets z (h.sub hz) with hf | ⟨_,he,hh,hb⟩
    · exact .inl (by rwa [hq,ht])
    refine .inr ⟨hy,hq.trans (he.trans hx.symm),ht.trans hh,active_or_big hy ?_⟩
    rw [hx]
    exact hb.imp (fun hv => mem_sdiff.mpr ⟨hv,hne⟩)
      (fun hbig => hbig.trans (card_le_card (e.preserves hne)))
  refine ⟨h.sub,active_small _ _ _ _,?_,fun y hy ho =>
    (e.keep y (.inl ho)).1.trans (h.fixed y hy ho)⟩
  intro y hy
  by_cases ho : y ∈ O
  · by_cases hl : a.x y ∈ L.image Subtype.val
    · obtain ⟨x,q,t,hr,hb⟩ := e.move _ hl
      obtain ⟨hx,hq,ht⟩ := hb y ho rfl
      rcases hr with ⟨z,hz,hn,rfl,rfl,rfl,_⟩ | ⟨z,hz,hn,rfl,rfl,rfl,_⟩
      · exact hinherit y ho z hz hn hx hq ht
      exact .inl (by rw [hq,ht]; exact (h.targets _ hz).resolve_right (fun h => hn h.1))
    obtain ⟨hx,hq,ht⟩ := e.keep y (.inr hl)
    exact hinherit y ho y ho hl hx hq ht
  obtain ⟨_,hq,ht⟩ := e.keep y (.inl ho)
  exact .inl (by rw [hq,ht]; exact (h.targets _ hy).resolve_right (fun h => ho h.1))

def prepend (x : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => f i

variable {M B : ℝ}

lemma schedule_prepend {x y z : ℕ} {c u : ℕ → ℕ} (hs : Schedule M B c u n)
    (hB : B ≤ x) (hstep : RoundSize M x y z) (hy : c 0 ≤ y) :
    Schedule M B (prepend x c) (prepend z u) (n+1) := by
  rintro (_ | i) hi
  · exact ⟨hB,⟨(Nat.mul_le_mul_left 46 hy).trans hstep.shrink,hstep.budget⟩⟩
  · exact hs i (by omega)

lemma Ready.iterate [Finite G] {V : Finset G} {a : Frame G} (h : Ready A V O F k H a) (s : Stage A V O W Z a)
    (ha : NoUniqueSums A) (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac)
    (hV : (V.card:ℝ) ≤ M) (hW : (W.card:ℝ) ≤ M) (hB : 2 ≤ B) :
    ∃ (U : Finset G) (b : Frame G) (P : Finset G) (n : ℕ) (c z : ℕ → ℕ),
      Ready A U O F k H b ∧ Stage A U O W Z b ∧ Rounds A P Z a n b ∧
      Schedule M B c z n ∧ c 0 = V.card ∧ (U.card:ℝ) ≤ B ∧
      P.card ≤ n + 2 * ∑ i ∈ range n, z i := by
  by_cases hcut : (V.card:ℝ) ≤ B
  · exact ⟨V,a,∅,0,fun _ => V.card,fun _ => 0,h,s,.nil,fun i hi => by omega,rfl,hcut,by simp⟩
  have hlt := lt_of_not_ge hcut
  have hv : 3 ≤ V.card := by
    have htwo : 2 < V.card := by exact_mod_cast hB.trans_lt hlt
    omega
  obtain ⟨S,T,D,b,hr,he,hu,hb⟩ := s.update ha hv h.small hp hV hW
  let U := active (V \ D.image Subtype.val) O k b
  have hu' : U.card ≤ V.card-D.card := by
    have hsub : D.image Subtype.val ⊆ V := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact i.property
    have hh := card_le_card (show U ⊆ V \ D.image Subtype.val from filter_subset _ _)
    rwa [card_sdiff_of_subset hsub,card_image_of_injective _ Subtype.val_injective] at hh
  have hdec : U.card < V.card := by have := hr.shrink; omega
  obtain ⟨V',b',Q,n,c,z,hready,hst,hround,hsch,hstart,hstop,hcost⟩ :=
    Ready.iterate (V:=U) (h.next he) (he.stage s (mem_insert_self _ _) U) ha hp
      ((Nat.cast_le.mpr hdec.le).trans hV) hW hB
  refine ⟨V',b',marks S T ∪ Q,n+1,prepend V.card c,prepend (S.card+T.card) z,
    hready,hst, (hround.mono subset_union_right).prepend (hu.mono subset_union_left),
    schedule_prepend hsch hlt.le hr (hstart.le.trans hu'),rfl,hstop,?_⟩
  rw [sum_range_succ']
  simp only [prepend]
  have hmarks := marks_le S T
  have hcard := card_union_le (marks S T) Q
  omega
termination_by V.card

/-- Run until the prescribed cutoff using a common final mark set.
The number of different sampled values counts both signs. -/
theorem Ready.pass [Finite G] (h : Ready A V O F k H a) (s : Stage A V O W Z a)
    (ha : NoUniqueSums A) (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac)
    (hV : (V.card:ℝ) ≤ M) (hW : (W.card:ℝ) ≤ M) (hB : 2 ≤ B) :
    ∃ (U : Finset G) (b : Frame G) (P : Finset G) (n : ℕ) (c z : ℕ → ℕ),
      Ready A U O F k H b ∧ Stage A U O W Z b ∧ Rounds A P Z a n b ∧
      Schedule M B c z n ∧ c 0 = V.card ∧ (U.card:ℝ) ≤ B ∧
      (P.card:ℝ) ≤ n + 11040 * M / Real.sqrt B := by
  obtain ⟨U,b,P,n,c,z,h',s',ht,hs,hc,hu,hm⟩ := h.iterate s ha hp hV hW hB
  refine ⟨U,b,P,n,c,z,h',s',ht,hs,hc,hu,?_⟩
  have hb := hs.marks ((Nat.cast_nonneg V.card).trans hV) (by linarith)
  have he := Nat.cast_le (α:=ℝ) |>.mpr hm
  push_cast at he
  rw [show 11040*M/Real.sqrt B = 2*(5520*M/Real.sqrt B) by ring]
  linarith

end
end Green27.Elimination
