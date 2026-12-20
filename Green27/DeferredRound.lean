import Green27.DeferredTrace
import Green27.Rectangle
import Green27.Basic

/-! Rows with ordinary and frozen outputs. The earlier frozen
representative stays free. The other representative is marked. -/

namespace Green27.Elimination
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A V O W P : Finset G} {a : Frame G} {Z : ℕ → Finset G}

lemma neg_values (A : Finset G) (f : G → G) : -values A f = values A f := by
  have h (z : G) (hz : z ∈ values A f) : -z ∈ values A f := by
    rcases mem_insert.mp hz with rfl | hz
    · simp [values]
    rcases mem_union.mp hz with hp | hn
    · exact mem_insert_of_mem (mem_union_right _ (neg_mem_neg hp))
    · obtain ⟨y,hy,rfl⟩ := mem_neg.mp hn
      rw [neg_neg]
      exact mem_insert_of_mem (mem_union_left _ hy)
  ext z
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hz
    exact h y hy
  · exact fun hz => mem_neg.mpr ⟨_,h z hz,neg_neg z⟩

/-- The ordinary labels O include the active blocks indexed by V
and waiting or permanent roots. W contains all named representatives. -/
structure Stage (A V O W : Finset G) (Z : ℕ → Finset G) (a : Frame G) : Prop where
  sub : O ⊆ A
  named : ∀ y ∈ O, a.x y ∈ W
  later : ∀ y ∈ A, y ∉ O → a.q y ∈ W
  frozen : ∀ y ∈ A, y ∉ O → ∀ t ≤ a.tag y, y - a.q y ∈ Z t
  zero : ∀ t, 0 ∈ Z t
  symm : ∀ t, -Z t = Z t

def block (O : Finset G) (a : Frame G) (i : G) := O.filter fun y => a.x y = i

def edges (A : Finset G) (a : Frame G) (P : Finset G) :=
  4 • (a.state A).ordinary + 2 • P

def link (A V : Finset G) (a : Frame G) (P : Finset G) (i j : V) :=
  i.val - j.val ∈ edges A a P

def finish (A V O : Finset G) (Z : ℕ → Finset G) (a : Frame G) (P : Finset G) (i : V) :=
  (∃ y ∈ O, a.x y ∉ V ∧ i.val - a.x y ∈ edges A a P) ∨
  (∃ y ∈ A, y ∉ O ∧ ∀ t ≤ a.tag y, i.val - a.q y ∈ 2 • Z t + edges A a P)

def covers (A V O : Finset G) (Z : ℕ → Finset G) (a : Frame G) (P : Finset G) :=
  Covered (link A V a P) (finish A V O Z a P)

lemma edges_neg (A : Finset G) (a : Frame G) (hp : -P = P) :
    -edges A a P = edges A a P := by
  unfold edges Frame.state
  simp only [neg_add, ← neg_nsmul,neg_values,hp]

lemma covers_ordinary {i : V} {y : G} (hy : y ∈ O) (hne : a.x y ≠ i.val)
    (h : i.val - a.x y ∈ edges A a P) : covers A V O Z a P i := by
  by_cases hv : a.x y ∈ V
  · exact .inr ⟨⟨_,hv⟩,fun e => hne (congrArg Subtype.val e),h⟩
  exact .inl (.inl ⟨_,hy,hv,h⟩)

def usable (A V O : Finset G) (Z : ℕ → Finset G) (a : Frame G) (i j : V) (w : G) :=
  ∀ P : Finset G, 0 ∈ P → -P = P → w ∈ P →
    (i.val ∈ P → covers A V O Z a P j) ∧ (j.val ∈ P → covers A V O Z a P i)

lemma two_marks {x y : G} (hp : -P = P) (hx : x ∈ P) (hy : y ∈ P) :
    x-y ∈ 2 • P := by
  rw [two_nsmul,sub_eq_add_neg]
  exact add_mem_add hx (hp ▸ neg_mem_neg hy)

lemma edge_four {A : Finset G} {a : Frame G} {b c d e : G}
    (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) :
    ((a.off d + a.off e) + (-a.off b + -a.off c)) ∈ 4 • (a.state A).ordinary := by
  rw [show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul]
  exact add_mem_add (add_mem_add (in_values _ hd).1 (in_values _ he).1)
    (add_mem_add (in_values _ hb).2 (in_values _ hc).2)

namespace Stage
variable (s : Stage A V O W Z a) {i j : V} {b c d e : G}
include s

lemma ordinary (hb : b ∈ block O a i.val) (hc : c ∈ block O a j.val)
    (hd : d ∈ O) (he : e ∈ O) (hs : b+c = d+e)
    (hleave : ¬ ((d ∈ block O a i.val ∧ e ∈ block O a j.val) ∨
      (e ∈ block O a i.val ∧ d ∈ block O a j.val)))
    (h0 : 0 ∈ P) (hi : ¬covers A V O Z a P i) (hj : ¬covers A V O Z a P j) :
    ∃ w ∈ W, usable A V O Z a i j w := by
  obtain ⟨hb,hbi⟩ := mem_filter.mp hb
  obtain ⟨hc,hcj⟩ := mem_filter.mp hc
  have hdiff : i.val + j.val - (a.x d + a.x e) ∈ 4 • (a.state A).ordinary := by
    convert edge_four (a:=a) (s.sub hb) (s.sub hc) (s.sub hd) (s.sub he) using 1
    unfold Frame.off
    rw [hbi,hcj]
    calc
      _ = i.val + j.val - (a.x d + a.x e) - (b+c) + (d+e) := by rw [hs]; abel
      _ = _ := by abel
  have hdiff' : i.val + j.val - (a.x d + a.x e) ∈ edges A a P := by
    simpa [edges] using add_mem_add hdiff (zero_mem_nsmul (n:=2) h0)
  have hdi : a.x d ≠ i.val := by
    intro heq
    have hne : a.x e ≠ j.val := fun hh => hleave
      (.inl ⟨mem_filter.mpr ⟨hd,heq⟩,mem_filter.mpr ⟨he,hh⟩⟩)
    apply hj (covers_ordinary he hne ?_)
    rwa [heq,add_sub_add_left_eq_sub] at hdiff'
  have hdj : a.x d ≠ j.val := by
    intro heq
    have hne : a.x e ≠ i.val := fun hh => hleave
      (.inr ⟨mem_filter.mpr ⟨he,hh⟩,mem_filter.mpr ⟨hd,heq⟩⟩)
    apply hi (covers_ordinary he hne ?_)
    rwa [heq,add_comm i.val,add_sub_add_left_eq_sub] at hdiff'
  refine ⟨_,s.named e he,?_⟩
  intro T _ ht hw
  constructor
  · intro hx
    apply covers_ordinary hd hdj
    unfold edges
    convert add_mem_add hdiff (two_marks ht hw hx) using 1
    abel
  · intro hx
    apply covers_ordinary hd hdi
    unfold edges
    convert add_mem_add hdiff (two_marks ht hw hx) using 1
    abel


lemma deferred (hb : b ∈ block O a i.val) (hc : c ∈ block O a j.val)
    (hd : d ∈ A) (hdo : d ∉ O) (he : e ∈ A) (hs : b+c = d+e)
    (hmin : e ∈ O ∨ a.tag d ≤ a.tag e) :
    ∃ w ∈ W, usable A V O Z a i j w := by
  obtain ⟨hb,hbi⟩ := mem_filter.mp hb
  obtain ⟨hc,hcj⟩ := mem_filter.mp hc
  have hlater : ∃ w ∈ W, ∀ t ≤ a.tag d, e-w ∈ Z t + (a.state A).ordinary := by
    by_cases h : e ∈ O
    · exact ⟨_,s.named e h,fun t _ => by
        simpa [Frame.off,Frame.state] using add_mem_add (s.zero t) (in_values a.off he).1⟩
    exact ⟨_,s.later e he h,fun t ht => by
      simpa using add_mem_add (s.frozen _ he h t (ht.trans (hmin.resolve_left h))) (a.pad A).1⟩
  obtain ⟨w,hw,hl⟩ := hlater
  have hdiff (t : ℕ) (ht : t ≤ a.tag d) :
      i.val+j.val-(a.q d+w) ∈ 2 • Z t + 4 • (a.state A).ordinary := by
    obtain ⟨f,hf,u,hu,heq⟩ := mem_add.mp (hl t ht)
    have hx := add_mem_add (add_mem_add (s.frozen _ hd hdo t ht) hf)
      (add_mem_add (add_mem_add hu (a.pad A).1)
        (add_mem_add (in_values a.off (s.sub hb)).2 (in_values a.off (s.sub hc)).2))
    rw [show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul,two_nsmul]
    convert hx using 1
    · rfl
    unfold Frame.off
    rw [hbi,hcj]
    calc
      _ = i.val+j.val-(a.q d+w) - (b+c) + (d+e) := by rw [hs]; abel
      _ = _ := by rw [sub_eq_iff_eq_add.mp heq.symm]; abel
  refine ⟨_,hw,?_⟩
  intro T _ hT ht
  constructor
  · intro hx
    refine .inl (.inr ⟨_,hd,hdo,?_⟩)
    intro t ht'
    unfold edges
    rw [← add_assoc]
    convert add_mem_add (hdiff t ht') (two_marks hT ht hx) using 1
    abel
  · intro hx
    refine .inl (.inr ⟨_,hd,hdo,?_⟩)
    intro t ht'
    unfold edges
    rw [← add_assoc]
    convert add_mem_add (hdiff t ht') (two_marks hT ht hx) using 1
    abel

lemma pair [Finite G] {k : ℕ} (ha : NoUniqueSums A)
    (hb : ∀ i : V, (block O a i.val).Nonempty ∧ (block O a i.val).card < k)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac)
    (h0 : 0 ∈ P) (hi : ¬covers A V O Z a P i) (hj : ¬covers A V O Z a P j) :
    ∃ w ∈ W, usable A V O Z a i j w := by
  obtain ⟨b,hb',c,hc,hout⟩ := Rectangle.exit_pair _ _ (hb i).1 (hb j).1 (hb i).2 (hb j).2 hp
  obtain ⟨d,hd,e,he,hs,hn⟩ := ha b (s.sub (mem_filter.mp hb').1) c (s.sub (mem_filter.mp hc).1)
  by_cases hdo : d ∈ O
  · by_cases heo : e ∈ O
    · exact s.ordinary hb' hc hdo heo hs (hout _ _ hs hn) h0 hi hj
    exact s.deferred hb' hc he heo hd (hs.trans (add_comm _ _)) (.inl hdo)
  by_cases hmin : e ∈ O ∨ a.tag d ≤ a.tag e
  · exact s.deferred hb' hc hd hdo he hs hmin
  push Not at hmin
  exact s.deferred hb' hc he hmin.1 hd (hs.trans (add_comm _ _)) (.inr hmin.2.le)


end Stage

def marks (S : Finset V) (T : Finset W) :=
  values (S.image Subtype.val ∪ T.image Subtype.val) id

lemma marks_left {S : Finset V} {T : Finset W} {i : V} (hi : i ∈ S) :
    i.val ∈ marks S T :=
  (in_values id (mem_union_left (T.image Subtype.val) (mem_image_of_mem Subtype.val hi))).1

lemma marks_right {S : Finset V} {T : Finset W} {i : W} (hi : i ∈ T) :
    i.val ∈ marks S T :=
  (in_values id (mem_union_right (S.image Subtype.val) (mem_image_of_mem Subtype.val hi))).1

lemma marks_le (S : Finset V) (T : Finset W) :
    (marks S T).card ≤ 1 + 2*(S.card + T.card) := by
  let B := S.image Subtype.val ∪ T.image Subtype.val
  have he : B.card ≤ S.card + T.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hh := card_union_le (B.image id) (-(B.image id))
  rw [card_neg,image_id] at hh
  have hi := card_insert_le 0 (B ∪ -B)
  change (insert 0 (B.image id ∪ -(B.image id))).card ≤ _
  rw [image_id]
  omega

theorem Stage.round [Finite G] {k : ℕ} (s : Stage A V O W Z a)
    (ha : NoUniqueSums A) (hv : 3 ≤ V.card)
    (hb : ∀ i : V, (block O a i.val).Nonempty ∧ (block O a i.val).card < k)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac)
    {M : ℝ} (hV : (V.card:ℝ) ≤ M) (hW : (W.card:ℝ) ≤ M) :
    ∃ (S : Finset V) (T : Finset W) (L : Finset V),
      RoundSize M V.card (V.card - L.card) (S.card + T.card) ∧
      ∀ i ∈ L, finish A V O Z a (marks S T) i ∨ ∃ j ∉ L, link A V a (marks S T) i j := by
  classical
  let P := marks (∅ : Finset V) (∅ : Finset W)
  let I := univ.filter fun i : V => ¬covers A V O Z a P i
  have hpair (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ I) :
      ∃ w : Option W, ∀ S : Finset V, ∀ T : Finset W, (∀ y, w = some y → y ∈ T) →
        (i ∈ S → covers A V O Z a (marks S T) j) ∧
        (j ∈ S → covers A V O Z a (marks S T) i) := by
    obtain ⟨w,hw,hu⟩ := s.pair ha hb hp (show 0 ∈ P from mem_insert_self _ _)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
    refine ⟨some ⟨w,hw⟩,?_⟩
    intro S T ht
    have hr := hu (marks S T) (mem_insert_self _ _) (neg_values _ _)
      (marks_right (S:=S) (ht ⟨w,hw⟩ rfl))
    exact ⟨fun h => hr.1 (marks_left h),fun h => hr.2 (marks_left h)⟩
  choose! f hf using hpair
  have hs (S : Finset V) (T : Finset W) (i j : V) (h : link A V a (marks S T) i j) :
      link A V a (marks S T) j i := by
    unfold link at *
    have hn := neg_mem_neg h
    rwa [edges_neg (P:=marks S T) A a (neg_values _ _),neg_sub] at hn
  have hc (i : V) (hi : i ∉ I) : covers A V O Z a P i := by
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have h := round_estimate I f (fun S T => link A V a (marks S T))
    (fun S T => finish A V O Z a (marks S T)) (by simpa using hv) hs hc
    (fun i hi j hj _ => hf i hi j hj) (by simpa using hV : (Fintype.card V:ℝ) ≤ M)
    (by simpa using hW)
  simpa using h

end
end Green27.Elimination
