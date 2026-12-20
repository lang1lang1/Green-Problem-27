import Green27.GroupingFrame

/-! The initial frame, assembled from the prepared table in every size range. -/

open Finset Real
open scoped Pointwise
noncomputable section

namespace Green27.Grouping
open Green27.Walk Green27.Preparation Green27.Elimination

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
  {d : First A} {t J : ℕ}

lemma exceptional_count (d : First A) (hn : 0 < A.card) :
    Fintype.card d.p.S ≤ d.I.card + 2*roundCut A.card := by
  have hu : K A.card ≤ roundCut A.card := by
    unfold K roundCut
    apply Nat.ceil_mono
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have hc := d.p.root_count (K A.card)
  have he := card_le_K_sq A.card
  rw [sq] at he
  have hle := Nat.le_of_mul_le_mul_right (hc.trans he) (K_pos hn)
  have := d.exceptional
  rw [Fintype.card_coe]
  omega

private lemma primary_only (I : Finset d.p.S) (Q : ℕ → Finset G)
    {X : Finset G} (source : StageSource d t J X)
    (he : (univ \ I).card ≤ 3*roundCut A.card)
    (hc : ∀ k ∈ Ico J (topLevel A.card t), ((Q k).card:ℝ) ≤
      8081*cutoff (density (K A.card) t) k)
    (h : ∀ i ∈ I, i.val ∈ X ∨
      ∃ k ∈ Ico J (topLevel A.card t), ∃ b ∈ Q k,
        i.val-b ∈ higher (Ico J (topLevel A.card t)) (original d t) k) :
    Nonempty (Stage d t J) := by
  let p := d.p.f 0
  have hp : ({p} : Finset d.p.S).Nonempty := singleton_nonempty p
  refine Layout.frame ⟨I,Q,∅,X,fun _ => {0},fun _ => mem_singleton_self _,fun _ => by simp,
    he,hc,empty_subset _,by simp; positivity,?_,{p},hp,1,by decide,by simp,?_,source⟩
  · intro i hi
    rcases h i hi with hx|⟨k,hk,b,hb,ho⟩
    · exact Or.inl hx
    · exact Or.inr ⟨k,hk,b,hb,mem_union_left _ (mem_union_left _ ho)⟩
  · intro j _ w hw hn
    exact (hn (mem_singleton.mp hw)).elim

variable {P : Type*} [Fintype P] [DecidableEq P] {q : P → ℕ} {y : P → d.p.S}
  {B : P → Finset d.p.S} {R : Finset d.p.S}

omit [DecidableEq P] in
private lemma primary_frame
    (fam : Family Subtype.val (Ico J (topLevel A.card t)) (original d t)
      d.I.card (density (K A.card) t) q B y)
    (I : Finset d.p.S) {X : Finset G} (source : StageSource d t J X)
    (he : (univ \ I).card ≤ 3*roundCut A.card)
    (indexing : ∀ i ∈ I, i.val ∈ X ∨ ∃ b, i ∈ B b) :
    Nonempty (Stage d t J) := by
  let Q := fun k => (univ.filter fun a => q a = k).image (Subtype.val ∘ y)
  apply primary_only I Q source he
  · intro k _
    have hd : 0 ≤ density (K A.card) t := by unfold density; positivity
    refine (Nat.cast_le.mpr card_image_le).trans ((fam.level_count k).trans ?_)
    rw [cutoff,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hd) (by positivity)
  · intro i hi
    rcases indexing i hi with hx|⟨b,hb⟩
    · exact Or.inl hx
    · exact Or.inr ⟨q b,fam.level b,(y b).val,
        mem_image_of_mem (Subtype.val ∘ y) (mem_filter.mpr ⟨mem_univ _,rfl⟩),
        fam.higher_offsets (fun _ => mem_insert_self _ _) le_rfl hb⟩

private lemma residue_frame (reg : Regime A.card t J) (hj : 10 ≤ J) (hA : 0 ∈ A)
    (hs : AtScale A (K A.card) t) (hm : roundCut A.card < d.I.card)
    (hM : Fintype.card d.p.S ≤ 3*d.I.card)
    (fam : Family Subtype.val (Ico J (topLevel A.card t)) (original d t)
      d.I.card (density (K A.card) t) q B y)
    (hr : Residue d.I R d.T (K A.card) t J)
    (indexing : ∀ i ∈ d.I \ R, ∃ b, i ∈ B b) :
    Nonempty (Stage d t J) := by
  classical
  let D := density (K A.card) t
  let W : ℕ := 2^J
  let z := Regime.denominator A.card
  have hX := exceptional_count d reg.positive
  have ht : 0 < t := hs.1
  have hd : D*t = (K A.card:ℝ)^2 := div_mul_cancel₀ _ (by positivity)
  have hu := reg.u_large
  have hN : Fintype.card d.p.S ≤ A.card := by rw [Fintype.card_coe]; exact card_le_card d.p.sub
  have hI : d.I.card ≤ A.card := (card_le_univ _).trans hN
  have hK := hI.trans (card_le_K_sq _)
  have he : (univ \ d.I).card ≤ 3*roundCut A.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  by_cases hr' : R.card ≤ roundCut A.card
  · refine primary_frame fam (d.I \ R) (.empty rfl) ?_
      (fun i hi => Or.inr (indexing i hi))
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_sdiff_of_subset hr.subset]
    omega
  have hr1 : roundCut A.card < R.card := by omega
  have hr2 : 0 < R.card := by omega
  have hfinish : StageSource d t J (R.image Subtype.val) → Nonempty (Stage d t J) := by
    intro h
    refine primary_frame fam d.I h he ?_
    intro i hi
    by_cases hiR : i ∈ R
    · exact Or.inl (mem_image_of_mem _ hiR)
    · exact Or.inr (indexing i (mem_sdiff.mpr ⟨hi,hiR⟩))
  by_cases hlarge : d.I.card*t^2 ≤ R.card*W^2*(K A.card)^2
  · obtain ⟨l,_,h⟩ := hr.large ht hs.2.1 (by omega) hM hK hd hlarge
    have hp : 0 < D := zero_lt_one.trans_le reg.d_lower
    exact hfinish (.dense R hr.subset hr1 rfl _ (by positivity) h)
  by_cases hpool : ∃ i U S, Pool d.I R d.T B (z^2) i U S
  · obtain ⟨i,U,S,h⟩ := hpool
    exact hfinish (.pool R U hr.subset hr1 rfl h.subset hM (h.eligible hr ht hd hj)
      (h.cost hr.subset d.table fam (fun _ => mem_insert_self _ _)))
  have hmid := le_of_not_ge hlarge
  have hw : 2 ≤ W := (show 2 ≤ 2^10 by decide).trans (Nat.pow_le_pow_right (by decide) hj)
  have hsmall := middle_fraction ht hs.2.1 hw hmid
  have hne : (d.I \ R).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset hr.subset]
    omega
  obtain ⟨i,hi⟩ := hne
  obtain ⟨p,_⟩ := indexing i hi
  have : Nonempty P := ⟨p⟩
  choose! g hg using indexing
  have hz : ∀ k, 0 ∈ original d t k := fun _ => mem_insert_self _ _
  have hs' : ∀ k, -original d t k = original d t k := fun _ => signed_neg _
  have hp := fam.cover_weight (n:=topLevel A.card t-1) (fun j hj' => by
    have := (mem_Ico.mp hj').2
    omega)
  have hbig : ∀ j ∈ Ico J (topLevel A.card t), D*((2:ℝ)^j)^3 ≤ d.I.card :=
    fun _ hj' => (reg.group_sizes (mem_Ico.mp hj').2).1.trans (Nat.cast_le.mpr hm.le)
  have hpop : ∀ j ∈ Ico J (topLevel A.card t), Fintype.card d.p.S*(2^j)^3 ≤ 3*(t*R.card) := by
    intro j hj'
    exact (Nat.mul_le_mul_right _ hN).trans ((reg.group_sizes (mem_Ico.mp hj').2).2.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr1.le)))
  have htW := (band_lengths _ _ _ reg.positive ht reg.j_lt).1
  obtain ⟨a⟩ := intermediate hr hr2 hM (by omega) (by omega) htW hd reg.d_lower hmid hK
    hs hA (fun i => d.p.sub i.property) d.table (early_zero d) (early_neg d)
    fam hz hs' hg hbig hpop reg.den_pos (reg.sampling_size.trans hm.le) hpool
    (fun _ ha => reg.sampled_budget (ha.trans hI) hp)
  exact a.layout hr2 he

/-- All cases of the grouping construction, with explicit common
bounds on the number of representatives, marks and stored terms. -/
theorem stage (reg : Regime A.card t J) (hj : 10 ≤ J) (hA : 0 ∈ A)
    (hs : AtScale A (K A.card) t) (d : First A) (hp : PrimaryStage d J t) :
    Nonempty (Stage d t J) := by
  classical
  rcases hp with hsmall | ⟨hm,hM,c,V,hV,hb,hr⟩
  · refine primary_only ∅ (fun _ => ∅) (.empty rfl) ?_ ?_ (by simp)
    · simpa using hsmall
    · intro k _
      simp only [card_empty,Nat.cast_zero]
      unfold cutoff density
      positivity
  obtain ⟨y,fam,indexing⟩ := index_family hV hb
  refine residue_frame reg hj hA hs hm (by simpa using hM) fam hr ?_
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  apply (indexing i).mpr
  exact ⟨hi,by by_contra! h; exact hn (mem_filter.mpr ⟨hi,h⟩)⟩

end Green27.Grouping
