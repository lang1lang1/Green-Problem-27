import Green27.Sampling

/-!
# One common sample for the nonfrequent rows in an elimination round

For a later external output, use the partner as a private right endpoint
and discard this copy after sampling. The same incidence bounds then
cover all rows, without a separate probability estimate for external ones.
-/

namespace Green27.Sampling
open Finset

noncomputable section
variable {I V W E : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Keep the number of marks bounded and cover at least one test in twenty. -/
theorem cover_fraction (g : I → Graph E V W) (A : Finset I)
    {σ : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1)
    (hg : ∀ i ∈ A, (g i).Regular σ 3 3) :
    ∃ M : Finset (V ⊕ W), (M.card : ℝ) ≤ 20 * σ * Fintype.card (V ⊕ W) ∧
      ∃ B ⊆ A, A.card ≤ 20*B.card ∧
        ∀ i ∈ B, ∃ e ∈ (g i).edges, (g i).ends e ⊆ M := by
  classical
  rcases A.eq_empty_or_nonempty with rfl|hne
  · exact ⟨∅,by simp; positivity,∅,by simp⟩
  obtain ⟨i,hi⟩ := hne
  obtain ⟨e,_⟩ := (hg i hi).nonempty
  have hv : 0 < Fintype.card (V ⊕ W) :=
    Fintype.card_pos_iff.mpr ⟨.inl ((g i).left e)⟩
  let u := σ * Fintype.card (V ⊕ W)
  have hu : 0 < u := by unfold u; positivity
  have ha : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
  obtain ⟨M,hM⟩ := one_sample g A hg hs hs' (by norm_num) (by norm_num)
    (20*u/A.card) (by positivity)
  have hle : (M.card:ℝ) + 20*u / A.card * (missed g A M).card ≤ 19*u := by
    refine hM.trans (le_of_eq ?_)
    change u + 20*u/A.card * ((1 - 1/(1+2*3+3))*A.card) = _
    field_simp
    ring
  have hcard : (M.card:ℝ) ≤ 20 * σ * Fintype.card (V ⊕ W) := by
    have hm : 0 ≤ 20*u/A.card * (missed g A M).card := by positivity
    rw [mul_assoc 20]
    change (M.card:ℝ) ≤ 20*u
    linarith
  have hmiss : 20 * (missed g A M).card ≤ 19 * A.card := by
    have h : 20*u/A.card * (missed g A M).card ≤ 19*u :=
      le_trans (le_add_of_nonneg_left (by positivity)) hle
    rw [div_mul_eq_mul_div, div_le_iff₀ ha] at h
    have hh : 20*((missed g A M).card:ℝ) ≤ 19 * (A.card:ℝ) := by
      apply le_of_mul_le_mul_left _ hu
      linarith
    exact_mod_cast hh
  let B := A.filter fun j => (g j).count M ≠ 0
  have eq : (missed g A M).card + B.card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun j => (g j).count M = 0)
  refine ⟨M, hcard, B, filter_subset _ _, by omega, ?_⟩
  intro j hj
  obtain ⟨k,hk⟩ := card_pos.mp (Nat.pos_of_ne_zero (mem_filter.mp hj).2)
  exact ⟨k,mem_filter.mp hk⟩

/-- For each input i the partners form a set and the later output is
either a representative (some w) or external (none). -/
def partnerGraph (P : Finset V) (f : V → Option W) : Graph V V (W ⊕ V) where
  edges := P
  left := id
  right := fun j => (f j).elim (.inr j) Sum.inl

omit [Fintype V] [Fintype W] in
private theorem degree_one {V : Type*} [DecidableEq V] (P : Finset V) (v : V) :
    ((P.filter (fun j => j = v)).card : ℝ) ≤ 1 := by
  rw [Nat.cast_le_one]
  exact card_le_one_iff.mpr
    (fun hj hk => Eq.trans (mem_filter.mp hj).2 (Eq.symm (mem_filter.mp hk).2))

omit [Fintype V] [Fintype W] in
private theorem regular_partner {a : ℝ} (ha : 1 ≤ a) (P : Finset V) (f : V → Option W)
    (hP : 3*a ≤ 8*P.card) (hdeg : ∀ w, ((P.filter (fun j => f j = some w)).card:ℝ)
      ≤ Real.sqrt a) : (partnerGraph P f).Regular (1 / Real.sqrt a) 3 3 := by
  have hs : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha
  have hs' : 0 < Real.sqrt a := by linarith
  have hs2 := Real.sq_sqrt (show 0 ≤ a by linarith)
  have hcard : 0 ≤ (P.card : ℝ) := by positivity
  have hd : Real.sqrt a ≤ 3*(1/Real.sqrt a)*P.card := by
    field_simp
    nlinarith
  have hpar : (1:ℝ) ≤ 3*(1/Real.sqrt a)^2*P.card := by
    field_simp
    nlinarith
  constructor
  · change P.Nonempty
    apply card_pos.mp
    exact Nat.cast_pos (α := ℝ) |>.mp (by linarith)
  · intro v
    exact (degree_one P v).trans (hs.trans hd)
  · rintro (w|v)
    · refine le_trans ?_ ((hdeg w).trans hd)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      obtain ⟨hj',h⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨hj',?_⟩
      cases he : f j <;> simp [partnerGraph,he] at h
      exact congrArg some h
    · refine le_trans ?_ ((degree_one P v).trans (hs.trans hd))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      obtain ⟨hj',h⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨hj',?_⟩
      cases he : f j <;> simp [partnerGraph,he] at h
      exact h
  · intro v w
    refine le_trans ?_ ((degree_one P v).trans hpar)
    exact Nat.cast_le.mpr (card_le_card (fun j hj =>
      mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩))

/-- Section 6.1. One round at rate 1/√a, with the constant in the mark count
independent of the number of active blocks. -/
theorem sample_round (A : Finset I) (P : I → Finset V) (f : I → V → Option W)
    {a : ℝ} (ha : 1 ≤ a)
    (hP : ∀ i ∈ A, 3*a ≤ 8*(P i).card)
    (hdeg : ∀ i ∈ A, ∀ w, (((P i).filter (fun j => f i j = some w)).card : ℝ)
      ≤ Real.sqrt a) :
    ∃ (S : Finset V) (T : Finset W),
      (S.card:ℝ) + T.card ≤ 20 * (2*Fintype.card V + (Fintype.card W:ℝ)) / Real.sqrt a ∧
      ∃ B ⊆ A, A.card ≤ 20*B.card ∧ ∀ i ∈ B, ∃ j ∈ P i, j ∈ S ∧
        ∀ w, f i j = some w → w ∈ T := by
  have hs : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha
  have hs' : 0 < Real.sqrt a := by linarith
  obtain ⟨M,hM,B,hsub,hcard,hh⟩ := cover_fraction (fun i => partnerGraph (P i) (f i)) A
    (one_div_pos.mpr hs') (one_div_le_one_div_of_le zero_lt_one hs |>.trans (by simp))
    (fun i hi => regular_partner ha _ _ (hP i hi) (hdeg i hi))
  refine ⟨M.toLeft,M.toRight.toLeft, ?_,B,hsub,hcard,?_⟩
  · have he : M.toLeft.card + M.toRight.toLeft.card ≤ M.card :=
      (Nat.add_le_add_left card_toLeft_le _).trans_eq card_toLeft_add_card_toRight
    have he' : (M.toLeft.card : ℝ) + M.toRight.toLeft.card ≤ M.card := by exact_mod_cast he
    refine (he'.trans hM).trans (le_of_eq ?_)
    simp only [Fintype.card_sum, Nat.cast_add]
    ring
  · intro i hi
    obtain ⟨j,hj,he⟩ := hh i hi
    refine ⟨j,hj,mem_toLeft.mpr (he (mem_insert_self _ _)),?_⟩
    intro w hw
    have hr := he (mem_insert_of_mem (mem_singleton_self _))
    simp [partnerGraph,hw] at hr
    exact mem_toLeft.mpr (mem_toRight.mpr hr)

end
end Green27.Sampling
