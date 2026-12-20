import Green27.EntropyPathCount
import Green27.EntropyRecovery

/-! Path reconstruction from its two independently shuffled matchings. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy
namespace Path

variable {Ω A V L ι : Type*} [Fintype Ω] [Fintype A] [Fintype V] [Fintype L] [Fintype ι]
  [DecidableEq A] [DecidableEq V] [DecidableEq L] [DecidableEq ι]
  {n : ℕ}

def candidates (first : A → V) (out : A → Bool → L)
    (color : ι → Bool) (i : ι) (y : Slot ι → L) (v : V) : Finset (Slot ι × Slot ι × A) :=
  univ.filter fun z => (color i = color z.1.1 ∧ color i = color z.2.1.1) ∧
    (first z.2.2 = v ∧ out z.2.2 true = y z.1 ∧ out z.2.2 false = y z.2.1)

omit [Fintype Ω] [Fintype V] [Fintype L] [DecidableEq ι] [DecidableEq A] in
lemma count_candidates (first : A → V) (out : A → Bool → L) (J : ι → Ω → A)
    (color : ι → Bool) (Y : Ω → Slot ι → L) (π : Ω → Equiv.Perm (Slot ι))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = out (J i ω) b)
    (hc : ∀ ω u, color (π ω u).1 = color u.1) (i : ι) (ω : Ω) :
    ((candidates first out color i (Y ω) (first (J i ω))).card : ℝ) =
      ∑ a, ∑ b, count first out J color i a b ω := by
  rw [← mul_one (((candidates first out color i (Y ω) (first (J i ω))).card : ℝ)),
    ← nsmul_eq_mul, ← sum_const, candidates, sum_filter]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Slot ι)]
  conv_lhs => rw [← Equiv.sum_comp (π ω)]
  apply sum_congr rfl
  intro a _
  conv_lhs => rw [← Equiv.sum_comp (π ω)]
  apply sum_congr rfl
  intro b _
  have h (u : Slot ι) : Y ω (π ω u) = out (J u.1 ω) u.2 := hy ω u.1 u.2
  simp_rw [hc,h]
  unfold count multiplicity
  by_cases hm : color i = color a.1 ∧ color i = color b.1
  · simp [hm.1, hm.1.symm.trans hm.2]
  · simp [hm]

/-- Encode the ordered pair of positions together with the original edge.
A true slot and its companion can have identical values. -/
def step (J : ι → Ω → A) (π : Ω → Equiv.Perm (Slot ι)) (i : ι) (ω : Ω) :=
  (π ω (i,true),π ω (i,false),J i ω)

def record (J : ι → Ω → A) (π : Ω → Equiv.Perm (Slot ι)) (ω : Ω) :=
  ((fun i => J i ω),π ω)

omit [Fintype Ω] [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A] in
private lemma step_record (J : ι → Ω → A) (π : Ω → Equiv.Perm (Slot ι))
    (ω ω' : Ω) (h : ∀ i, step J π i ω = step J π i ω') : record J π ω = record J π ω' := by
  apply Prod.ext
  · exact funext fun i => (Prod.mk.inj (Prod.mk.inj (h i)).2).2
  · change π ω = π ω'
    apply Equiv.ext
    rintro ⟨i,b⟩
    obtain ⟨ht,hr⟩ := Prod.mk.inj (h i)
    have hf := (Prod.mk.inj hr).1
    cases b
    · exact hf
    · exact ht

/-- With the start given, every edge starts at the preceding endpoint. -/
def Follows (first last : A → V) (J : Fin n → Ω → A) (v : Ω → V) :=
  ∀ i ω, first (J i ω) =
    if h : i.val = 0 then v ω else last (J ⟨i.val-1, by omega⟩ ω)

omit [Fintype V] [Fintype L] in
private lemma possible_subset (first last : A → V) (out : A → Bool → L)
    (J : Fin n → Ω → A) (v : Ω → V) (color : Fin n → Bool)
    (Y : Ω → Slot (Fin n) → L) (π : Ω → Equiv.Perm (Slot (Fin n)))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = out (J i ω) b)
    (hc : ∀ ω u, color (π ω u).1 = color u.1)
    (hf : Follows first last J v) (i : Fin n) (ω : Ω) :
    possibilities (history Y v (step J π) i.val) (step J π i)
        (history Y v (step J π) i.val ω) ⊆
      candidates first out color i (Y ω) (first (J i ω)) := by
  intro t ht
  obtain ⟨ω',hω',rfl⟩ := mem_image.mp ht
  obtain ⟨ey,ev,eh⟩ := (history_iff _ _ _ _ _ _).mp (mem_filter.mp hω').2
  have ef : first (J i ω') = first (J i ω) := by
    rw [hf i ω', hf i ω]
    split
    · exact ev
    · let j : Fin n := ⟨i.val-1, by omega⟩
      exact congrArg last (Prod.mk.inj (Prod.mk.inj (eh j (by dsimp [j]; omega))).2).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ⟨(hc ω' (i,true)).symm, (hc ω' (i,false)).symm⟩, ef, ?_, ?_⟩
  · rw [← ey]; exact (hy ω' i true).symm
  · rw [← ey]; exact (hy ω' i false).symm

theorem path_recovery (P : Walk.Law Ω) (first last : A → V) (out : A → Bool → L)
    (J : Fin n → Ω → A) (v : Ω → V) (color : Fin n → Bool)
    (Y : Ω → Slot (Fin n) → L) (π : Ω → Equiv.Perm (Slot (Fin n)))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = out (J i ω) b)
    (hc : ∀ ω u, color (π ω u).1 = color u.1)
    (hf : Follows first last J v) {Δ q : ℝ} (h : Bounds first out Δ)
    (hp : SlotBounds P first J color q) (hq : 0 ≤ q) (hd : 0 ≤ Δ) :
    H P (record J π) ≤ H P Y + Real.log (Fintype.card V) +
      n * Real.log (budget n (Fintype.card A) (Fintype.card L) q Δ) := by
  apply chain_recovery P Y v (step J π) _ (by unfold budget; positivity) _ (step_record J π)
  intro i
  have hh := candidate_bound P J color i h hp hq hd
  rw [Fintype.card_fin] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (P.positive ω).le
  rw [← count_candidates _ out _ _ Y π hy hc]
  apply Nat.cast_le.mpr
  apply card_le_card
  convert possible_subset first last out J v color Y π hy hc hf i ω using 2

abbrev Positions (color : ι → Bool) (b : Bool) := {u : Slot ι // color u.1 = b}

def half (color : ι → Bool) (b : Bool) (Y : Ω → Slot ι → L) (ω : Ω) (u : Positions color b) :=
  Y ω u.val

omit [DecidableEq ι] in
private lemma half_card (P : Walk.Law Ω) (color : ι → Bool) (b : Bool)
    (Y : Ω → Slot ι → L) :
    H P (half color b Y) ≤
      (Fintype.card (Positions color b) : ℝ) * Real.log (Fintype.card L) := by
  apply (entropy_le_log_card P _).trans
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr (outcome_card_pos P (half color b Y))
  apply (Real.log_le_log hpos (Nat.cast_le.mpr (card_le_univ _))).trans
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

omit [DecidableEq ι] in
private lemma length_sum (color : ι → Bool) :
    Fintype.card (Positions color true) + Fintype.card (Positions color false) =
      2 * Fintype.card ι := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  simp_rw [← Bool.not_eq_true]
  rw [card_filter_add_card_filter_not, card_univ,Fintype.card_prod,Fintype.card_bool,mul_comm]

theorem path_information (P : Walk.Law Ω) (first last : A → V) (out : A → Bool → L)
    (J : Fin n → Ω → A) (v : Ω → V) (color : Fin n → Bool)
    (Y : Ω → Slot (Fin n) → L) (π : Ω → Equiv.Perm (Slot (Fin n)))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = out (J i ω) b)
    (hc : ∀ ω u, color (π ω u).1 = color u.1)
    (hf : Follows first last J v) {Δ q D : ℝ} (h : Bounds first out Δ)
    (hp : SlotBounds P first J color q) (hq : 0 ≤ q) (hd : 0 ≤ Δ)
    (hD : 0 < D) (hprob : ∀ ω, mass P (record J π) (record J π ω) ≤ 1 / D) :
    info P (half color true Y) (half color false Y) ≤
      2 * n * Real.log (Fintype.card L) - Real.log D + Real.log (Fintype.card V) +
      n * Real.log (budget n (Fintype.card A) (Fintype.card L) q Δ) := by
  have hjoin : H P Y ≤ H P (pair (half color true Y) (half color false Y)) := by
    apply entropy_mono
    intro ω ω' e
    obtain ⟨ht,hf⟩ := Prod.mk.inj e
    funext u
    cases he : color u.1
    · exact congrFun hf ⟨u,he⟩
    · exact congrFun ht ⟨u,he⟩
  have hbound : Real.log D ≤ H P (record J π) := by
    have hh := sum_le_sum (s := univ) fun ω _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (mass_pos P _ ω) (hprob ω)) (P.positive ω).le
    rw [← sum_mul, P.total, one_mul, Real.log_div one_ne_zero hD.ne', Real.log_one, zero_sub] at hh
    unfold H
    exact le_neg.mpr hh
  have hsize : (Fintype.card (Positions color true) : ℝ) +
      Fintype.card (Positions color false) = 2 * (n : ℝ) := by
    exact_mod_cast (length_sum color).trans (by rw [Fintype.card_fin])
  have hsum := add_le_add (half_card P color true Y) (half_card P color false Y)
  rw [← add_mul, hsize] at hsum
  have hrec := path_recovery P first last out J v color Y π hy hc hf h hp hq hd
  unfold info
  linarith only [hrec,hbound,hjoin,hsum]

end Path

end Green27.Entropy
