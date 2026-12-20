import Green27.GroupingConnection

/-! Selecting partners for large and intermediate remainders (Section 5.2). -/

open Finset Real

namespace Green27.Grouping
open Green27.Walk

variable {L : Type*} [DecidableEq L] {I H R : Finset L}
  {table : Table L} {K t lo hi : ℕ} {D : ℝ}

/-- Every retained partner is distinct from the input. Both of its outputs
have small multiplicity in the original table. -/
structure Usable (I : Finset L) (table : Table L) (Δ : ℝ) (i : L) (J : Finset L) : Prop where
  input : i ∈ I
  subset : J ⊆ I.erase i
  cap : ∀ j ∈ J, ∀ u, table i j true = u ∨ table i j false = u →
    ((partners I table i u).card : ℝ) ≤ Δ

variable {Δ : ℝ} {i : L} {J J' : Finset L}

lemma Usable.mono (h : Usable I table Δ i J) (hj : J' ⊆ J) :
    Usable I table Δ i J' :=
  ⟨h.input,hj.trans h.subset,fun j hj' => h.cap j (hj hj')⟩

lemma Usable.orient (h : Usable I table Δ i J) : Oriented I table i J
    (fun j => table i j true) (fun j => table i j false) :=
  ⟨h.input,h.subset,fun _ _ => Or.inl ⟨rfl,rfl⟩⟩

lemma Usable.col (h : Usable I table Δ i J) (hp : 0 ≤ Δ) (b : Bool) (u : L) :
    ((J.filter (fun j => table i j b = u)).card : ℝ) ≤ Δ := by
  have hc : J.filter (fun j => table i j b = u) ⊆ partners I table i u := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h.subset hj,by cases b <;> simp_all⟩
  rcases (J.filter (fun j => table i j b = u)).eq_empty_or_nonempty with he | ⟨j,hj⟩
  · simpa [he] using hp
  exact (Nat.cast_le.mpr (card_le_card hc)).trans
    (h.cap _ (mem_filter.mp hj).1 _ (mem_filter.mp (hc hj)).2)

lemma Usable.degree (h : Usable I table Δ i J) (hp : 0 ≤ Δ) (u : L) :
    ((J.filter (fun j => table i j true = u ∨ table i j false = u)).card : ℝ) ≤ Δ := by
  have hc : J.filter (fun j => table i j true = u ∨ table i j false = u) ⊆
      partners I table i u := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h.subset hj,he⟩
  rcases (J.filter (fun j => table i j true = u ∨ table i j false = u)).eq_empty_or_nonempty
    with he | ⟨j,hj⟩
  · simpa [he] using hp
  exact (Nat.cast_le.mpr (card_le_card hc)).trans
    (h.cap _ (mem_filter.mp hj).1 _ (mem_filter.mp hj).2)

variable [Fintype L]

/-- Form of (10) used by the case split. -/
structure Residue (I R : Finset L) (table : Table L) (K t lo : ℕ) : Prop where
  subset : R ⊆ I
  rare : ∀ i ∈ R, ∀ l ≥ lo,
    ((high I table K t l i).card : ℝ) ≤ I.card / (2 * (2:ℝ)^l)

lemma residue_of_colors {color : L → ℕ}
    (h : ∀ i ∈ I, color i ∉ Ico lo hi → ∀ l ≥ lo,
      ((high I table K t l i).card : ℝ) ≤ I.card / (2 * (2:ℝ)^l)) :
    Residue I (I.filter fun i => color i ∉ Ico lo hi) table K t lo :=
  ⟨filter_subset _ _,fun _ hi => h _ (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩

lemma usable_sdiff (hi : i ∈ I) (hJ : J ⊆ I.erase i) (ht : 0 < t) (he : D*t = (K:ℝ)^2)
    (l : ℕ) : Usable I table (((2^l:ℕ):ℝ)*D) i (J \ high I table K t l i) := by
  refine ⟨hi,sdiff_subset.trans hJ,?_⟩
  intro j hj u hu
  obtain ⟨hj,hnot⟩ := mem_sdiff.mp hj
  have hlt : (partners I table i u).card * t < 2^l * K^2 := by
    by_contra! hn
    exact hnot (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hn⟩,
      mem_filter.mpr ⟨hJ hj,hu⟩⟩)
  apply le_of_mul_le_mul_right _ (by exact_mod_cast ht : 0 < (t:ℝ))
  rw [mul_assoc _ D,he]
  exact_mod_cast hlt.le

lemma Residue.loss (h : Residue I R table K t lo) (hi : i ∈ R) {l : ℕ} (hl : lo ≤ l) :
    (high I table K t l i).card * (2 * 2^l) ≤ I.card := by
  have he := (le_div_iff₀ (by positivity : 0 < 2 * (2:ℝ)^l)).mp (h.rare i hi l hl)
  exact_mod_cast he

/-- Every input has at least 90 percent of the remainder as partners
once 10m ≤ 2^l r. -/
theorem Residue.dense (h : Residue I R table K t lo) (ht : 0 < t)
    (he : D*t = (K:ℝ)^2) (hr : 20 ≤ R.card)
    {l : ℕ} (hl : lo ≤ l) (hm : 10*I.card ≤ 2^l * R.card) :
    ∀ i ∈ R, ∃ J ⊆ R, 9*R.card ≤ 10*J.card ∧ Usable I table (((2^l:ℕ):ℝ)*D) i J := by
  intro i hi
  let b := high I table K t l i
  have hle : b.card * 20 ≤ R.card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^l)
    have hh := h.loss hi hl
    calc
      _ = 10 * (b.card * (2 * 2^l)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hh).trans hm
  have hs : R.erase i ⊆ I.erase i := erase_subset_erase i h.subset
  refine ⟨R.erase i \ b, sdiff_subset.trans (erase_subset _ _), ?_,
    usable_sdiff (h.subset hi) hs ht he l⟩
  have h₁ : (R.erase i).card ≤ (R.erase i \ b).card + b.card := card_le_card_sdiff_add_card
  have h₂ := card_erase_add_one hi
  omega

/-- At the cutoff, every set of at least m/200 grouped partners gives
a common pool of size at least m/250 after frequency exclusions. -/
theorem Residue.pool (h : Residue I R table K t lo) (ht : 0 < t)
    (he : D*t = (K:ℝ)^2) (hl : 10 ≤ lo) (hp : J ⊆ I \ R)
    (hm : I.card ≤ 200*J.card) :
    ∀ i ∈ R, ∃ T ⊆ J, I.card ≤ 250*T.card ∧ Usable I table (((2^lo:ℕ):ℝ)*D) i T := by
  intro i hi
  have hs : J ⊆ I.erase i := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp (hp hj)
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩
  let b := high I table K t lo i
  refine ⟨J \ b,sdiff_subset,?_,usable_sdiff (h.subset hi) hs ht he lo⟩
  have h₁ : J.card ≤ (J \ b).card + b.card := card_le_card_sdiff_add_card
  have h₂ : b.card * 2048 ≤ I.card :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hl))).trans
      (h.loss hi le_rfl)
  omega

lemma Residue.grouped_partners (h : Residue I R table K t lo) (ht : 0 < t)
    (he : D*t = (K:ℝ)^2) (hl : 2 ≤ lo) (hr : 4*R.card ≤ I.card)
    (hi : i ∈ R) :
    ∃ J ⊆ I \ R, I.card ≤ 2*J.card ∧ Usable I table (((2^lo:ℕ):ℝ)*D) i J := by
  have hs : I \ R ⊆ I.erase i := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩
  let b := high I table K t lo i
  refine ⟨(I \ R) \ b,sdiff_subset,?_,usable_sdiff (h.subset hi) hs ht he lo⟩
  have h₁ : (I \ R).card ≤ ((I \ R) \ b).card + b.card := card_le_card_sdiff_add_card
  have h₂ : b.card * 8 ≤ I.card :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hl))).trans
      (h.loss hi le_rfl)
  have h₃ := card_sdiff_add_card_eq_card h.subset
  omega

/-- The enlarged output alphabet consists of R and the original exceptional
labels. Its size is at most 3r whenever at most 2r labels are exceptional. -/
lemma Residue.enlarged (h : Residue I R table K t lo)
    (hM : Fintype.card L ≤ I.card + 2 * R.card) :
    (univ \ (I \ R)).card ≤ 3 * R.card := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_sdiff_of_subset h.subset]
  omega

/-- Types of rows with first input i. -/
def Both (I H : Finset L) (table : Table L) (Δ : ℝ) (i : L) : Prop :=
  ∃ J ⊆ H, I.card ≤ 10*J.card ∧ Usable I table Δ i J ∧
    ∀ j ∈ J, table i j true ∈ H ∧ table i j false ∈ H

def Mixed (I H : Finset L) (table : Table L) (Δ : ℝ) (i : L) : Prop :=
  ∃ (J : Finset L) (U V : L → L), I.card ≤ 10*J.card ∧ Usable I table Δ i J ∧
    Oriented I table i J U V ∧ ∀ j ∈ J, U j ∈ H ∧ V j ∉ H

def Neither (I H : Finset L) (table : Table L) (Δ : ℝ) (i : L) : Prop :=
  ∃ J : Finset L, I.card ≤ 10*J.card ∧ Usable I table Δ i J ∧
    ∀ j ∈ J, table i j true ∉ H ∧ table i j false ∉ H

omit [Fintype L] in
lemma split_outputs (hj : J ⊆ H) (hsize : I.card ≤ 2*J.card) (h : Usable I table Δ i J) :
    Both I H table Δ i ∨ Mixed I H table Δ i ∨ Neither I H table Δ i := by
  let inBoth := fun j => table i j true ∈ H ∧ table i j false ∈ H
  let outBoth := fun j => table i j true ∉ H ∧ table i j false ∉ H
  let A := J.filter inBoth
  let B := J.filter (fun j => ¬inBoth j)
  let C := B.filter outBoth
  let M := B.filter (fun j => ¬outBoth j)
  have ha : A.card + B.card = J.card := card_filter_add_card_filter_not _
  have hc : C.card + M.card = B.card := card_filter_add_card_filter_not _
  have hs : M ⊆ J := (filter_subset _ _).trans (filter_subset _ _)
  by_cases h₁ : I.card ≤ 10*A.card
  · exact Or.inl ⟨A,(filter_subset _ _).trans hj,h₁,h.mono (filter_subset _ _),
      fun _ hm => (mem_filter.mp hm).2⟩
  by_cases h₂ : I.card ≤ 10*C.card
  · exact Or.inr (Or.inr ⟨C,h₂,h.mono ((filter_subset _ _).trans (filter_subset _ _)),
      fun _ hm => (mem_filter.mp hm).2⟩)
  let U := fun j => if table i j true ∈ H then table i j true else table i j false
  let V := fun j => if table i j true ∈ H then table i j false else table i j true
  refine Or.inr (Or.inl ⟨M,U,V,by omega,h.mono hs,
    ⟨h.input,hs.trans h.subset,?_⟩,?_⟩)
  · intro j _
    by_cases hh : table i j true ∈ H <;> simp [U,V,hh]
  · intro j hmem
    obtain ⟨hb,ho⟩ := mem_filter.mp hmem
    have hn := (mem_filter.mp hb).2
    unfold inBoth at hn
    unfold outBoth at ho
    by_cases hh : table i j true ∈ H
    · exact ⟨by simp [U,hh],by simpa [V,hh] using (fun hv => hn ⟨hh,hv⟩)⟩
    · have hf : table i j false ∈ H := by by_contra! h'; exact ho ⟨hh,h'⟩
      simp [U,V,hh,hf]

variable {P : Type*} [Nonempty P] {B : P → Finset L}

private noncomputable def liftTo (S : Finset L) [Nonempty S] (f : L → L) (j : L) : S :=
  if h : f j ∈ S then ⟨f j,h⟩ else Classical.arbitrary _

omit [Fintype L] in
private lemma liftTo_val (S : Finset L) [Nonempty S] (f : L → L) {j : L} (hj : f j ∈ S) :
    (liftTo S f j).val = f j := by simp [liftTo,hj]

omit [Fintype L] in
private lemma grouped_letter (indexing : ∀ a ∈ H, ∃ b : P, a ∈ B b) :
    ∃ g : L → P, ∀ a ∈ H, a ∈ B (g a) := by
  classical
  have h : ∀ a, ∃ b : P, a ∈ H → a ∈ B b := by
    intro a
    by_cases ha : a ∈ H
    · obtain ⟨b,hb⟩ := indexing a ha
      exact ⟨b,fun _ => hb⟩
    · exact ⟨Classical.arbitrary _,fun hh => (ha hh).elim⟩
  exact Classical.axiomOfChoice h

lemma mixed_data {T : Finset L} [Nonempty ↥(univ \ H)] {W : ℕ}
    (indexing : ∀ u ∈ H, ∃ b : P, u ∈ B b)
    (h : ∀ i ∈ T, Mixed I H table (W*D) i) :
    Nonempty (MixedPartners I T (univ \ H) table W D B) := by
  classical
  obtain ⟨g,hg⟩ := grouped_letter indexing
  choose! J U V hsize hus hor hmem using h
  let V' := fun i => liftTo (univ \ H) (V i)
  have hv : ∀ i ∈ T, ∀ j ∈ J i, (V' i j).val = V i j := by
    intro i hi j hj
    exact liftTo_val _ _ (mem_sdiff.mpr ⟨mem_univ _,(hmem i hi j hj).2⟩)
  refine ⟨J,U,fun i j => g (U i j),V',?_,hsize,?_,?_⟩
  · intro i hi
    refine ⟨(hor i hi).input,(hor i hi).valid,?_⟩
    intro j hj
    rw [hv i hi j hj]
    exact (hor i hi).order j hj
  · exact fun i hi j hj => hg _ (hmem i hi j hj).1
  · intro i hi b
    by_cases he : ∃ j ∈ J i, V' i j = b
    · obtain ⟨j,hj,rfl⟩ := he
      left
      rw [hv i hi j hj]
      apply (hus i hi).cap j hj
      exact ((hor i hi).order j hj).elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)
    · exact Or.inr fun j hj hh => he ⟨j,hj,hh⟩

lemma neither_data [Nonempty ↥(univ \ H)] (h : Neither I H table Δ i) (hΔ : 0 ≤ Δ) :
    ∃ (J : Finset L) (U V : L → ↥(univ \ H)),
      Oriented I table i J (fun j => (U j).val) (fun j => (V j).val) ∧
      I.card ≤ 20 * J.card ∧
      (∀ b, ((J.filter (fun j => U j = b)).card : ℝ) ≤ Δ) ∧
      (∀ b, ((J.filter (fun j => V j = b)).card : ℝ) ≤ Δ) := by
  obtain ⟨J,hs,hus,hf⟩ := h
  let f (b : Bool) := liftTo (univ \ H) (fun j => table i j b)
  have he : ∀ j ∈ J, ∀ b, (f b j).val = table i j b := by
    intro j hj b
    have h₀ := hf j hj
    apply liftTo_val
    exact mem_sdiff.mpr ⟨mem_univ _,by cases b; exact h₀.2; exact h₀.1⟩
  have hl : ∀ b, ∀ a, ((J.filter fun j => f b j = a).card : ℝ) ≤ Δ := by
    intro b a
    apply le_trans _ (hus.col hΔ b a.val)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,(he j hj b).symm.trans (congrArg Subtype.val ha)⟩
  refine ⟨J,f true,f false,⟨hus.input,hus.subset,?_⟩,by omega,hl true,hl false⟩
  exact fun j hj => Or.inl ⟨(he j hj true).symm,(he j hj false).symm⟩

theorem Residue.trichotomy [Nonempty ↥(univ \ (I \ R))]
    (h : Residue I R table K t lo) (ht : 0 < t)
    (he : D*t = (K:ℝ)^2) (hl : 2 ≤ lo) (hr : 4*R.card ≤ I.card)
    (indexing : ∀ a ∈ I \ R, ∃ b : P, a ∈ B b) :
    ∃ T₀ T₁ T₂ : Finset L, R = T₀ ∪ T₁ ∪ T₂ ∧ Disjoint T₀ T₁ ∧
      Disjoint T₀ T₂ ∧ Disjoint T₁ T₂ ∧
      (∀ i ∈ T₀, Both I (I \ R) table (((2^lo:ℕ):ℝ)*D) i) ∧
      Nonempty (MixedPartners I T₁ (univ \ (I \ R)) table (2^lo) D B) ∧
      (∀ i ∈ T₂, Neither I (I \ R) table (((2^lo:ℕ):ℝ)*D) i) := by
  classical
  let A := R.filter (Both I (I \ R) table (((2^lo:ℕ):ℝ)*D))
  let C := (R \ A).filter (Mixed I (I \ R) table (((2^lo:ℕ):ℝ)*D))
  have ha : A ⊆ R := filter_subset _ _
  have hc : C ⊆ R \ A := filter_subset _ _
  refine ⟨A,C,(R \ A) \ C,?_,?_,?_,disjoint_sdiff,fun i hi => (mem_filter.mp hi).2,
    mixed_data indexing (fun i hi => (mem_filter.mp hi).2),?_⟩
  · rw [union_assoc,union_sdiff_of_subset hc,union_sdiff_of_subset ha]
  · exact Disjoint.mono_right hc disjoint_sdiff
  · exact Disjoint.mono_right sdiff_subset disjoint_sdiff
  · intro i hi
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hi
    obtain ⟨hr',hna⟩ := mem_sdiff.mp ha
    obtain ⟨J,hj,hs,hus⟩ := h.grouped_partners ht he hl hr hr'
    exact ((split_outputs hj hs hus).resolve_left
      (fun hb => hna (mem_filter.mpr ⟨hr',hb⟩))).resolve_left
        (fun hb => hc (mem_filter.mpr ⟨ha,hb⟩))

end Green27.Grouping

