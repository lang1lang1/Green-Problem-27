import Green27.EntropyRows

/-! The two entropy alternatives of the grouping stage. -/

open Finset Real
open scoped Classical Pointwise
noncomputable section
universe u
namespace Green27.Grouping
open Walk Elimination Entropy Entropy.Draw

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A X R : Finset G}
    {d : First A} {a : Alphabet G} {t J b r e : ℕ} {C : ℝ}

/-- The dense remainder is counted by a path whose next label lies
in the intersection of two eligible rows. -/
theorem dense_source
    (hx : a.X = signed X)
    (S : Finset d.p.S) (hr : S ⊆ d.I) (hne : roundCut A.card < S.card)
    (hX : X = S.image Subtype.val) (Δ : ℝ) (hp : 0 < Δ)
    (h : DenseRows d.I S d.T (K A.card) t (2^J) Δ)
    (hR : early d ⊆ R) (ht : 128 ≤ t) (hk : t ≤ K A.card)
    (hu : 20 ≤ roundCut A.card) (hn : log A.card ≤ t)
    (her : ∀ v ≤ r*t, E (early d) v ≤ t) (hlen : r*t ≤ errorLength a.s b t)
    (hC : sourceCost (2^J) r ≤ C) :
    ExternalSource A R a t J b r e C := by
  have hs : 20 ≤ S.card := hu.trans hne.le
  have hd : 0 < S.card := by omega
  let n := (S.card+1)/2
  have hn' : 0 < n := by unfold n; omega
  let _ : NeZero n := ⟨hn'.ne'⟩
  let _ : Nonempty S := (card_pos.mp hd).to_subtype
  have hw : 1 ≤ (2:ℕ)^J := Nat.one_le_pow _ _ (by decide)
  have hratio := dense_ratios hw (by omega) hk hd (by unfold n; omega : S.card ≤ 250*n)
    h.ratio h.root h.degree
  choose Q hq hsize huse using fun i : S => h.rows i.val i.property
  rw [hX] at hx
  have hsize' (i : S) : n ≤ (Q i).card ∧ (Q i).card ≤ S.card :=
    ⟨by have := hsize i; unfold n; omega,card_le_card (hq i)⟩
  refine source_of_rows hx (card_pos.mp hd) hR ht hk her hlen hC hd hp.le hratio
    Q huse hq hsize' ?_
  intro s hs' hlen' hcard B _ _ f
  have hdense (i : S) :
      9*Fintype.card S ≤ 10*(Shuffle.partners (Draw.eligible S Q) i).card := by
    rw [Fintype.card_coe,row_card i (hq i)]
    exact hsize i
  have hint : 5*n ≤ 4*Fintype.card S := by rw [Fintype.card_coe]; unfold n; omega
  have hlog : log (Fintype.card S) ≤ t := by
    have he : S.card ≤ A.card := (card_le_card hr).trans
      ((card_le_univ _).trans (by rw [Fintype.card_coe]; exact card_le_card d.p.sub))
    rw [Fintype.card_coe]
    exact (log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr he)).trans hn
  have hm : 0 < Fintype.card d.p.S :=
    hd.trans_le ((card_le_card hr).trans (card_le_univ _))
  have he : 0 ≤ ∑ j ∈ a.s, E (a.F j) e := sum_nonneg fun _ _ => log_natCast_nonneg _
  cases s with
  | zero => omega
  | succ m =>
    obtain ⟨Z,hz,hmem,hcost⟩ := dense_rule (by omega : 0 < m)
      (Draw.eligible S Q) (outputRows S S d.T) (label S) Subtype.val (err d S S)
      (fun i v _ => err_eq i v) (early d) (early_zero d) (err_mem huse) hp.le
      hdense hint (row_preimages huse d.multiplicity) (row_degree huse hp.le) f
    have hlen'' : m+1 ≤ Fintype.card S := by rwa [Fintype.card_coe]
    have he' := partner_rate (Draw.eligible S Q) (early d) ⟨_,early_zero d⟩ hw ht hk hm
      hn' hp.le hs' hlen'' hlen' (by simpa only [Fintype.card_coe] using hratio) hlog
      (her _ (Nat.le_of_succ_le hlen'))
    exact ⟨Z,hz,hmem,hcost.trans (he'.trans (le_add_of_nonneg_right he))⟩

private lemma pool_ratios (d : First A) (ht : 0 < t) (hk : t ≤ K A.card)
    (hi : 0 < d.I.card) (hM : Fintype.card d.p.S ≤ 3*d.I.card)
    (J : ℕ) {n : ℕ} (hn : d.I.card ≤ 250*n) :
    Ratios (Fintype.card d.p.S) d.I.card n t (factor (2^J) (K A.card) t)
      (((2^J:ℕ):ℝ) * density (K A.card) t) := by
  have he : density (K A.card) t*t = (K A.card:ℝ)^2 := div_mul_cancel₀ _ (by positivity)
  have hx : d.I.card ≤ (K A.card)^2 := (card_le_univ _).trans
    (by rw [Fintype.card_coe]; exact (card_le_card d.p.sub).trans (card_le_K_sq _))
  have hw : 1 ≤ (2:ℕ)^J := Nat.one_le_pow _ _ (by decide)
  have hb : d.I.card*t^2 ≤ d.I.card*(2^J)^2*(K A.card)^2 := by
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hk 2)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hl : (2:ℕ)^J*t^2 ≤ 20*(2^J)^2*(K A.card)^2 := by
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hk 2)
    exact (le_self_pow₀ hw (by decide : 2 ≠ 0)).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨h₁,h₂,h₃⟩ := large_estimates ht hi hM hx he hb hl
  exact dense_ratios hw ht hk hi hn h₁ h₂ h₃

/-- In the common-pool alternative, the partner sum is supported on an
ordinary iterated sumset. The group representatives and their offsets
are counted by the pool estimate at that same length. -/
theorem pool_source
    (hx : a.X = signed X) (hs : a.s = Ico J (topLevel A.card t)) (hf : a.F = original d t)
    (S U : Finset d.p.S) (hr : S ⊆ d.I) (hne : roundCut A.card < S.card)
    (hX : X = S.image Subtype.val) (hU : U ⊆ d.I \ S)
    (hM : Fintype.card d.p.S ≤ 3*d.I.card)
    (rows : ∀ i ∈ S, ∃ T ⊆ U, d.I.card ≤ 250*T.card ∧
      Usable d.I d.T (((2^J:ℕ):ℝ) * density (K A.card) t) i T)
    (cost : ∀ v : ℕ, E (U.image Subtype.val) v ≤
      (2*(Regime.denominator A.card)^2:ℕ) *
        log ((2*(Regime.denominator A.card)^2+2*v+1:ℕ):ℝ) + E (early d) v +
      ∑ j ∈ Ico J (topLevel A.card t), E (original d t j) (8*v))
    (hR : early d ⊆ R) (ht : 128 ≤ t) (hk : t ≤ K A.card)
    (hu : 20 ≤ roundCut A.card)
    (hn : ((2*(Regime.denominator A.card)^2:ℕ):ℝ) *
      log ((2*(Regime.denominator A.card)^2+2*(r*t)+1:ℕ):ℝ) ≤ t)
    (her : ∀ v ≤ r*t, E (early d) v ≤ t) (hlen : r*t ≤ errorLength a.s b t)
    (he : 8*(r*t) ≤ e) (hC : sourceCost (2^J) r ≤ C) :
    ExternalSource A R a t J b r e C := by
  have hd : 0 < S.card := by omega
  have hi := hd.trans_le (card_le_card hr)
  let n := (d.I.card+249)/250
  have hn' : 0 < n := by unfold n; omega
  let _ : NeZero n := ⟨hn'.ne'⟩
  have hratio := pool_ratios d (by omega) hk hi hM J (by unfold n; omega : d.I.card ≤ 250*n)
  choose Q hq hsize huse using fun i : S => rows i.val i.property
  have hsize' (i : S) : n ≤ (Q i).card ∧ (Q i).card ≤ d.I.card :=
    ⟨by have := hsize i; unfold n; omega,card_le_card ((hq i).trans (hU.trans sdiff_subset))⟩
  have hz : 0 ≤ (((2^J:ℕ):ℝ) * density (K A.card) t) := by unfold density; positivity
  rw [hX] at hx
  refine source_of_rows hx (card_pos.mp hd) hR ht hk her hlen hC hi hz hratio
    Q huse hq hsize' ?_
  intro s hs' hlen' _ B _ _ f
  obtain ⟨i,hmem⟩ := card_pos.mp hd
  have hne : U.Nonempty := card_pos.mp
    ((hn'.trans_le (hsize' ⟨i,hmem⟩).1).trans_le (card_le_card (hq _)))
  let _ : Nonempty U := hne.to_subtype
  have hlow (i : S) : n ≤ (Shuffle.partners (Draw.eligible U Q) i).card := by
    rw [row_card i (hq i)]
    exact (hsize' i).1
  obtain ⟨Z,hz',hmem',hc⟩ := independent_rule (Draw.eligible U Q) hlow (label U)
    (U.image Subtype.val) (fun v => mem_image_of_mem _ v.property) f
  refine ⟨Z,hz',hmem',hc.trans ((cost s).trans (add_le_add ?_ ?_))⟩
  · have hlabel : ((2*(Regime.denominator A.card)^2:ℕ):ℝ) *
        log ((2*(Regime.denominator A.card)^2+2*s+1:ℕ):ℝ) ≤ t := by
      apply le_trans _ hn
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
    have hlog := log_nonneg ((one_le_div (by positivity : (0:ℝ) < t)).mpr (Nat.cast_le.mpr hk))
    have hrate := mul_le_mul_of_nonneg_right (pathRate_lower (2^J) r)
      (by positivity : 0 ≤ (t:ℝ)*(1+log ((K A.card:ℝ)/t)))
    linarith only [hlabel,her s hlen',hrate,Nat.cast_nonneg (α:=ℝ) t,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hlog]
  · rw [hs,hf]
    exact sum_le_sum fun j _ => log_mono (nsmul_subset_nsmul (Subset.refl _)
      (show (0:G) ∈ original d t j from mem_insert_self _ _)
      ((Nat.mul_le_mul_left 8 hlen').trans he))

end Green27.Grouping
