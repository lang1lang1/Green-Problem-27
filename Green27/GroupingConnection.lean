import Green27.GroupingFamily

/-! Connecting the selected groups and eligible partner rows to the two
applications of Lemma 3.1 in the intermediate range. -/

open Finset Real
open scoped Pointwise

namespace Green27.Grouping
open Green27.Walk

variable {L P : Type*} [DecidableEq L] [Fintype P] [DecidableEq P] {G : Type*}
  [AddCommGroup G] [DecidableEq G]

/-- Eligible partners for inputs with one grouped output. U denotes the
grouped letter, Y its group, and V the ungrouped letter. -/
structure MixedPartners (I T R : Finset L) (table : Table L) (W : ℕ) (D : ℝ)
    (B : P → Finset L) where
  J : L → Finset L
  U : L → L → L
  Y : L → L → P
  V : L → L → R
  orient : ∀ i ∈ T, Oriented I table i (J i) (U i) (fun j => (V i j).val)
  large : ∀ i ∈ T, I.card ≤ 10*(J i).card
  group : ∀ i ∈ T, ∀ j ∈ J i, U i j ∈ B (Y i j)
  cap : ∀ i ∈ T, ∀ b : R, ((partners I table i b.val).card : ℝ) ≤ W * D ∨
    (∀ j ∈ J i, V i j ≠ b)

variable {I T R : Finset L} {table : Table L} {x : L → G} {F : ℕ → Finset G}
  {D : ℝ} {q : P → ℕ} {B : P → Finset L} {y : P → L}
  {lo hi r W t : ℕ} {E : Finset G}

lemma restrict_oriented {i : L} {J J' : Finset L} {U V : L → L}
    (h : Oriented I table i J U V) (hs : J' ⊆ J) : Oriented I table i J' U V :=
  ⟨h.input,hs.trans h.valid,fun j hj => h.order j (hs hj)⟩

lemma column_le {i : L} {J : Finset L} {U : L → L} {V : L → R}
    (h : Oriented I table i J U (fun j => (V j).val)) (b : R) :
    (J.filter (fun j => V j = b)).card ≤ (partners I table i b.val).card := by
  apply card_le_card
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  apply mem_filter.mpr
  refine ⟨h.valid hj,?_⟩
  rw [← he]
  exact (h.order j hj).elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)

namespace MixedPartners

variable (a : MixedPartners I T R table W D B)

def fiber (i : L) (b : P) := (a.J i).filter (fun j => a.Y i j = b)

def freq (i : L) (b : P) := (a.fiber i b).card

def lowSet (q : P → ℕ) (r : ℕ) (i : L) : Finset P :=
  univ.filter (fun b => a.freq i b * (2^(q b))^3 < W*r)

def low (q : P → ℕ) (r : ℕ) (i : L) : Finset L :=
  (a.J i).filter (fun j => a.Y i j ∈ a.lowSet q r i)

def differences (q : P → ℕ) (r : ℕ) (x : L → G) (y : P → L) (j : ℕ) :=
  secondary T univ q r a.freq x (fun b => x (y b)) j

lemma low_card (q : P → ℕ) (r : ℕ) (i : L) :
    (a.low q r i).card = ∑ b ∈ a.lowSet q r i, a.freq i b := by
  unfold low freq fiber
  exact (sum_card_fiberwise_eq_card_filter _ _ _).symm

lemma low_freq (q : P → ℕ) (r : ℕ) (i : L) (b : P) :
    ((a.low q r i).filter (fun j => a.Y i j = b)).card * (2^(q b))^3 ≤ W*r := by
  by_cases hb : b ∈ a.lowSet q r i
  · apply le_trans _ (mem_filter.mp hb).2.le
    apply Nat.mul_le_mul_right
    exact card_le_card fun j hj => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
  · have he : (a.low q r i).filter (fun j => a.Y i j = b) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hm,hj⟩ := mem_filter.mp hj
      exact hb (hj ▸ (mem_filter.mp hm).2)
    simp [he]

lemma low_cap (q : P → ℕ) (r : ℕ) (hD : 0 < D) {i : L} (hi : i ∈ T) (b : R) :
    (((a.low q r i).filter (fun j => a.V i j = b)).card : ℝ) ≤ W*D := by
  have hs : a.low q r i ⊆ a.J i := filter_subset _ _
  rcases a.cap i hi b with he | he
  · exact (Nat.cast_le.mpr (column_le (V := a.V i)
      (restrict_oriented (a.orient i hi) hs) b)).trans he
  · have hz : (a.low q r i).filter (fun j => a.V i j = b) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      exact he j (hs (mem_filter.mp hj).1) (mem_filter.mp hj).2
    rw [hz,card_empty,Nat.cast_zero]
    positivity

variable {a}

theorem select (a : MixedPartners I T R table (2^lo) D B)
    (fam : Family x (Ico lo hi) F I.card D q B y)
    (hD : 1 ≤ D) (hr : 0 < r) (hm : r ≤ I.card) (hl : 0 < lo) :
    ∃ (color : L → ℕ) (U : ℕ → Finset (Finset L)),
      (∀ j ∈ Ico lo hi, Blocks x (a.differences q r x y j) (colorClass T color j)
        (T.card+1) (U j) ∧ ((U j).card : ℝ) ≤ 7841 * D * ((2:ℝ)^j)^3) ∧
      ∀ i ∈ T, color i ∉ Ico lo hi → I.card ≤ 20 * (a.low q r i).card := by
  have hf : ∀ i ∈ T, I.card ≤ 10 * ∑ b, a.freq i b := by
    intro i hi
    have he : (a.J i).card = ∑ b, a.freq i b := by
      unfold freq fiber
      exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    rw [← he]
    exact a.large i hi
  obtain ⟨c,U,hU,h⟩ := mixed_groups T univ q a.freq x (fun b => x (y b)) hD fam.mass
    hr hm hl (fun b _ => fam.level b) hf
  refine ⟨c,U,hU,?_⟩
  intro i hi hn
  rw [low_card]
  exact h i hi hn

variable [Fintype L]

/-- The witness for the mixed field of TableData, with exactly its higher
offset set and numerical bounds. -/
theorem witness (a : MixedPartners I T R table (2^lo) D B)
    (fam : Family x (Ico lo hi) F I.card D q B y) (hD : 0 < D)
    (hs : ∀ j ∈ Ico lo hi, D * ((2:ℝ)^j)^3 ≤ I.card)
    (ht : (I.card:ℝ) ≤ t * D) (hr : 0 < r) (hl : 0 < lo)
    (hM : ∀ j ∈ Ico lo hi, Fintype.card L * (2^j)^3 ≤ 3*(t*r))
    (hz : ∀ j, 0 ∈ F j) :
    ∀ j ∈ Ico lo hi, ∀ d ∈ a.differences q r x y j, d ≠ 0 →
      ∃ (i y' : L) (u : ℕ) (U' V' : Finset L) (a' : L → L) (e : L → R),
        (d = x i - x y' ∨ -d = x i - x y') ∧ Oriented I table i V' a' (fun l => (e l).val) ∧
        (∀ l ∈ V', a' l ∈ U') ∧ (∀ l ∈ U', x l - x y' ∈ higher (Ico lo hi) F j) ∧ 2^j ≤ u ∧
        U'.card * u^3 ≤ 2*t ∧ Fintype.card L * u^3 ≤ 3*(t*r) ∧ r*2^j ≤ V'.card*u^3 := by
  intro j hj d hd hn
  let S := T.biUnion fun i => (mixedNbr univ q r (a.freq i) j).image (fun b => x i - x (y b))
  have hh : ∃ e ∈ S, d = e ∨ -d = e := by
    rcases mem_union.mp ((mem_insert.mp hd).resolve_left hn) with he | he
    · exact ⟨d,he,Or.inl rfl⟩
    · obtain ⟨z,hz,rfl⟩ := mem_neg.mp he
      exact ⟨z,hz,Or.inr (neg_neg _)⟩
  obtain ⟨d',hd',he⟩ := hh
  obtain ⟨i,hi',him⟩ := mem_biUnion.mp hd'
  obtain ⟨b,hmem,rfl⟩ := mem_image.mp him
  have hlevel := (mem_filter.mp hmem).2
  obtain ⟨hle,hf⟩ := layer_freq hr (hl.trans_le (mem_Ico.mp hj).1) hlevel
  refine ⟨i,y b,2^(q b),B b,a.fiber i b,a.U i,a.V i,he,
    restrict_oriented (a.orient i hi') (filter_subset _ _),?_,
    fun l hl => fam.higher_offsets hz hle hl,
    Nat.pow_le_pow_right (by decide) hle,fam.nat_size hD hs ht b,hM _ (fam.level b),hf⟩
  intro l h
  rw [← (mem_filter.mp h).2]
  exact a.group i hi' l (mem_filter.mp h).1


end MixedPartners

noncomputable def directCost (c : ℕ) : ℝ := 4 * (3 * (budget c (720*49) : ℝ) + 1)^2
noncomputable def directDegree (c : ℕ) : ℕ := 6 * budget c (720*49) + 2*c

def DirectBound (A X O : Finset G) (t lo N c : ℕ) : Prop :=
  ∃ (Z : Finset G) (l : ℕ), N • signed X ⊆ Z + l • O ∧
    log Z.card ≤ directCost c * Green27.E A t * psi lo ∧
    l ≤ (2^lo)^(directDegree c) * t

private lemma to_direct {A X O : Finset G} {N c : ℕ}
    (h : ∃ (Z : Finset G) (l : ℕ), N • signed X ⊆ Z + l • O ∧
      log Z.card ≤ 4 * (3 * (budget c (720*49) : ℝ) + 1)^2 *
        log (t • A).card * (1 + log ((2^lo:ℕ):ℝ))^2 / √((2^lo:ℕ):ℝ) ∧
      l ≤ (2^lo)^(6 * budget c (720*49) + 2*c) * t) :
    DirectBound A X O t lo N c := by
  obtain ⟨Z,l,hZ,hc,hl⟩ := h
  refine ⟨Z,l,hZ,?_,hl⟩
  unfold directCost Green27.E psi
  rwa [← mul_div_assoc]

variable [Fintype L] [Nonempty L] [Nonempty R]

/-- Direct count for the remaining mixed inputs. The color hypothesis is
the final conclusion of MixedPartners.select. -/
theorem MixedPartners.direct [Nonempty P] (a : MixedPartners I T R table (2^lo) D B)
    (fam : Family x (Ico lo hi) F I.card D q B y)
    (h : TableBounds I x table E)
    (hD : 0 < D) (hbig : ∀ j ∈ Ico lo hi, D * ((2:ℝ)^j)^3 ≤ I.card)
    (hr : r ≤ ⌈(t:ℝ)/(2^lo:ℕ)⌉₊ ^ 2) (hR : R.card ≤ 3*r)
    (hsmall : ((2^lo:ℕ):ℝ) * r * D ≤ (⌈(t:ℝ)/(2^lo:ℕ)⌉₊ : ℝ) * I.card)
    (hm : 0 < I.card) (hM : Fintype.card L ≤ 3*I.card)
    (hl : 0 < lo) (ht : 2^lo ≤ t) {N c : ℕ} (hN : N ≤ c * (2^lo)^c * t)
    {A : Finset G} (hA : 0 ∈ A) (hx : ∀ j, x j ∈ A) (hz : ∀ j, 0 ∈ F j)
    (hF : 0 ∈ E + higher (Ico lo hi) F lo)
    (hsym : ∀ f ∈ E + higher (Ico lo hi) F lo, -f ∈ E + higher (Ico lo hi) F lo)
    (scale : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      log (k • A).card ≤ log (t • A).card * √((k : ℝ)/t))
    (color : L → ℕ)
    (low : ∀ i ∈ T, color i ∉ Ico lo hi → I.card ≤ 20 * (a.low q r i).card) :
    DirectBound A ((T.filter fun i => color i ∉ Ico lo hi).image x)
      (E + higher (Ico lo hi) F lo) t lo N c := by
  have hw : 2 ≤ 2^lo := by simpa using (Nat.pow_le_pow_right (n := 2) (by decide) hl)
  let lvl (b : P) := 2^(q b)
  have hq : ∀ b, 0 < lvl b := fun b => pow_pos (by decide) _
  have hS : totalWeight lvl ≤ 49*D := by
    simpa [totalWeight,lvl,weight] using fam.mass
  apply to_direct
  apply direct_cover (B := B) (p := weightedLaw lvl hq) (R := R) A _
    (higher (Ico lo hi) F lo) t (2^lo) N c h hw ht hN hA hx hF hsym
    (fun b => x (y b)) (fun b => hx (y b))
    (fun b _ h => fam.higher_offsets hz (mem_Ico.mp (fam.level b)).1 h)
    hm (by norm_num : (1:ℝ) ≤ 49) hM _ scale
  intro d hd
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hd
  obtain ⟨hi,hn⟩ := mem_filter.mp hi'
  have hs : a.low q r i ⊆ a.J i := filter_subset _ _
  refine ⟨i,a.low q r i,a.U i,a.Y i,a.V i,rfl,restrict_oriented (a.orient i hi) hs,
    fun j hj => a.group i hi j (hs hj),low i hi hn,?_⟩
  apply grouped_loads lvl hq hD (by norm_num) hS hR hr hsmall _
    (a.low_freq q r i) (a.low_cap q r hD hi)
  intro b
  simpa [lvl] using fam.real_size hD hbig b

/-- Direct count when both outputs lie in the ungrouped alphabet R. -/
theorem ungrouped_direct (h : TableBounds I x table E)
    (hD : 0 < D) (hr : r ≤ ⌈(t:ℝ)/(2^lo:ℕ)⌉₊ ^ 2) (hR : R.card ≤ 3*r)
    (hsmall : ((2^lo:ℕ):ℝ) * r * D ≤ (⌈(t:ℝ)/(2^lo:ℕ)⌉₊ : ℝ) * I.card)
    (hm : 0 < I.card) (hrm : r ≤ I.card) (hM : Fintype.card L ≤ 3*I.card)
    (hl : 0 < lo) (ht : 2^lo ≤ t) {N c : ℕ} (hN : N ≤ c * (2^lo)^c * t)
    {A O : Finset G} (hA : 0 ∈ A) (hx : ∀ j, x j ∈ A) (hz : 0 ∈ O)
    (hF : 0 ∈ E+O) (hsym : ∀ f ∈ E+O, -f ∈ E+O)
    (scale : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      log (k • A).card ≤ log (t • A).card * √((k : ℝ)/t))
    (rows : ∀ i ∈ T, ∃ (J : Finset L) (U V : L → R),
      Oriented I table i J (fun j => (U j).val) (fun j => (V j).val) ∧
      I.card ≤ 20 * J.card ∧
      (∀ b, ((J.filter (fun j => U j = b)).card : ℝ) ≤ ((2^lo:ℕ):ℝ)*D) ∧
      (∀ b, ((J.filter (fun j => V j = b)).card : ℝ) ≤ ((2^lo:ℕ):ℝ)*D)) :
    DirectBound A (T.image x) (E+O) t lo N c := by
  have hw : 2 ≤ 2^lo := by simpa using (Nat.pow_le_pow_right (n := 2) (by decide) hl)
  apply to_direct
  apply direct_cover (B := fun a : R => {a.val}) (p := Law.flat R) (R := R) A _ O
    t (2^lo) N c h hw ht hN hA hx hF hsym (fun b => x b.val) (fun b => hx b.val)
    (by intro a b hb; rw [mem_singleton.mp hb,sub_self]; exact hz)
    hm (by norm_num : (1:ℝ) ≤ 49) hM _ scale
  intro d hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  obtain ⟨J,U,V,ho,hJ,hU,hV⟩ := rows i hi
  refine ⟨i,J,fun j => (U j).val,U,V,rfl,ho,fun _ _ => mem_singleton_self _,hJ,?_⟩
  have hs := ungrouped_loads hD hR hr hrm hsmall hU hV
  refine ⟨hs.small,?_,?_,?_⟩
  · intro b
    exact (hs.first b).trans (by gcongr; norm_num)
  · intro b
    exact (hs.second b).trans (by gcongr; norm_num)
  · intro b
    exact (hs.groups b).trans (by gcongr; norm_num)

end Green27.Grouping

