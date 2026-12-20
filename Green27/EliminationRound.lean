import Green27.Merging
import Green27.RoundSampling

/-!
# One elimination round

The active blocks are indexed by V. A named later output is an element of W
and an external later output is denoted by none. Marking either input and
the named later output covers the opposite input. Initial cancellations
are accounted for separately.
-/

noncomputable section
namespace Green27
open Finset

namespace Elimination

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private def fiber (P : Finset V) (f : V → Option W) (w : W) :=
  P.filter fun j => f j = some w

private def frequent (P : Finset V) (f : V → Option W) :=
  univ.filter fun w => Real.sqrt (Fintype.card V) < (fiber P f w).card

private def lightPartners (P : Finset V) (f : V → Option W) :=
  P.filter fun j => ∀ w, f j = some w → w ∉ frequent P f

omit [DecidableEq V] in
private theorem frequent_bound (ha : 3 ≤ Fintype.card V) (P : Finset V) (f : V → Option W) :
    ((frequent P f).card : ℝ) ≤ Real.sqrt (Fintype.card V) := by
  have h1 (j : V) : ∑ w ∈ frequent P f, (if f j = some w then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_boole, Nat.cast_le_one]
    exact card_le_one_iff.mpr fun hs ht =>
      Option.some.inj (Eq.trans (mem_filter.mp hs).2.symm (mem_filter.mp ht).2)
  have ha' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr ha')
  rw [← sq, Real.sq_sqrt ha'.le]
  calc
    _ = ∑ _ ∈ frequent P f, Real.sqrt (Fintype.card V) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ w ∈ frequent P f, ((fiber P f w).card : ℝ) :=
      sum_le_sum fun _ hw => (mem_filter.mp hw).2.le
    _ = ∑ j ∈ P, ∑ w ∈ frequent P f, (if f j = some w then (1:ℝ) else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (sum_boole _ _).symm
    _ ≤ ∑ _ ∈ P, (1:ℝ) := sum_le_sum fun j _ => h1 j
    _ ≤ _ := by simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ P)

omit [DecidableEq V] in
private theorem light_degree (P : Finset V) (f : V → Option W) (w : W) :
    (((lightPartners P f).filter (fun j => f j = some w)).card : ℝ)
      ≤ Real.sqrt (Fintype.card V) := by
  by_cases hw : w ∈ frequent P f
  · have h0 : (lightPartners P f).filter (fun j => f j = some w) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj', he⟩ := mem_filter.mp hj
      exact (mem_filter.mp hj').2 w he hw
    rw [h0,card_empty,Nat.cast_zero]
    exact Real.sqrt_nonneg _
  have hb : ((fiber P f w).card:ℝ) ≤ Real.sqrt (Fintype.card V) :=
    le_of_not_gt (fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (filter_subset _ _)))) hb

omit [DecidableEq V] [DecidableEq W] in
/-- At most a constant times (|V|+|W|)/√|V| labels suffice to
cover a positive proportion of the remaining inputs. -/
theorem marking (A : Finset V) (f : V → V → Option W)
    (covered : Finset V → Finset W → V → Prop)
    (ha : 3 ≤ Fintype.card V) (hA : 7*Fintype.card V ≤ 8*A.card)
    (hrow : ∀ i ∈ A, ∀ j ∈ A, j ≠ i → ∀ (S : Finset V) (T : Finset W),
      (∀ w, f i j = some w → w ∈ T) →
      (i ∈ S → covered S T j) ∧ (j ∈ S → covered S T i)) :
    ∃ (S : Finset V) (T : Finset W),
      (S.card:ℝ) + T.card ≤ 20 * (2*(Fintype.card V:ℝ) + Fintype.card W) /
        Real.sqrt (Fintype.card V) ∧
      ∃ B ⊆ A, A.card ≤ 20*B.card ∧ ∀ i ∈ B, covered S T i := by
  classical
  let n := Fintype.card V
  let P := fun i => A.erase i
  let Q := fun i => lightPartners (P i) (f i)
  by_cases hd : ∀ i ∈ A, 3*n ≤ 8*(Q i).card
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
    obtain ⟨S,T,hc,B,hB,hs,hit⟩ :=
      Sampling.sample_round A Q f hn
        (fun i hi => by exact_mod_cast hd i hi) (fun i _ => light_degree _ _)
    refine ⟨S,T,hc,B,hB,hs,?_⟩
    intro i hi
    obtain ⟨j,hj,hSj,ht⟩ := hit i hi
    obtain ⟨hne,hja⟩ := mem_erase.mp (mem_filter.mp hj).1
    exact (hrow i (hB hi) j hja hne S T ht).2 hSj
  push Not at hd
  obtain ⟨i,hi,hfew⟩ := hd
  let B := P i \ Q i
  let T := frequent (P i) (f i)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
  have hsq := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have hl := Real.one_le_sqrt.mpr hn
  have ht : (T.card : ℝ) ≤ Real.sqrt n := frequent_bound ha _ _
  have hb : B ⊆ A := sdiff_subset.trans (erase_subset _ _)
  refine ⟨{i},T,?_,B,hb,?_,?_⟩
  · rw [card_singleton,Nat.cast_one]
    apply (le_div_iff₀ (show 0 < Real.sqrt n by linarith)).mpr
    have hacc := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg n)
    change (1+(T.card:ℝ))*Real.sqrt n ≤ 20*(2*(n:ℝ) + Fintype.card W)
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card W)]
  · have hsize : (P i).card = A.card - 1 := card_erase_of_mem hi
    have hq : Q i ⊆ P i := filter_subset _ _
    have hmax : A.card ≤ n := card_le_univ _
    have hba : B.card = (P i).card - (Q i).card := card_sdiff_of_subset hq
    unfold n at *
    omega
  · intro j hj
    obtain ⟨hp,hnq⟩ := mem_sdiff.mp hj
    have hne := (mem_erase.mp hp).1
    apply (hrow i hi j (hb hj) hne {i} T ?_).1 (mem_singleton_self _)
    intro w he
    by_contra hnw
    exact hnq (mem_filter.mpr ⟨hp,fun w' hw' => by
      have heq := Option.some.inj (hw'.symm.trans he)
      rwa [heq]⟩)

end Elimination

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]

/-- Either an active block has a terminal formula or a difference to an
active block with a distinct representative. -/
def Covered (R : V → V → Prop) (T : V → Prop) (i : V) : Prop :=
  T i ∨ ∃ j, j ≠ i ∧ R i j

/-- The cancellation, marking and merging steps of Section 6.1. No two
eliminated vertices depend on one another. -/
theorem elimination_round
    (A : Finset V) (f : V → V → Option W)
    (R : Finset V → Finset W → V → V → Prop)
    (terminal : Finset V → Finset W → V → Prop)
    (ha : 3 ≤ Fintype.card V)
    (hs : ∀ S T i j, R S T i j → R S T j i)
    (hc : ∀ i ∉ A, Covered (R ∅ ∅) (terminal ∅ ∅) i)
    (hrow : ∀ i ∈ A, ∀ j ∈ A, j ≠ i → ∀ (S : Finset V) (T : Finset W),
      (∀ w, f i j = some w → w ∈ T) →
      (i ∈ S → Covered (R S T) (terminal S T) j) ∧
      (j ∈ S → Covered (R S T) (terminal S T) i)) :
    ∃ (S : Finset V) (T : Finset W),
      (S.card:ℝ) + T.card ≤ 20 * (2*(Fintype.card V:ℝ) + Fintype.card W) /
        Real.sqrt (Fintype.card V) ∧
      ∃ L : Finset V, Fintype.card V ≤ 46*L.card ∧
        ∀ i ∈ L, terminal S T i ∨ ∃ j ∉ L, R S T i j := by
  have hcov : ∃ (S : Finset V) (T : Finset W),
      (S.card:ℝ) + T.card ≤ 20 * (2*(Fintype.card V:ℝ) + Fintype.card W) /
        Real.sqrt (Fintype.card V) ∧
      ∃ B : Finset V, Fintype.card V ≤ 23*B.card ∧
        ∀ i ∈ B, Covered (R S T) (terminal S T) i := by
    by_cases hA : 7*Fintype.card V ≤ 8*A.card
    · obtain ⟨S,T,hm,B,_,hle,hw⟩ :=
        Elimination.marking A f (fun S T => Covered (R S T) (terminal S T)) ha hA hrow
      exact ⟨S,T,hm,B,by omega,hw⟩
    · refine ⟨∅,∅,by simp; positivity,univ \ A,?_,fun i hi => hc i (mem_sdiff.mp hi).2⟩
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      omega
  obtain ⟨S,T,hm,B,hb,h⟩ := hcov
  have hcB : ∀ i ∈ B, terminal S T i ∨ ∃ j ∈ univ, j ≠ i ∧ R S T i j := by
    intro i hi
    simpa only [mem_univ,true_and,Covered] using h i hi
  obtain ⟨L,_,hn,ht⟩ := merging_from_covered univ B _ _ (subset_univ _) (hs S T) hcB
  refine ⟨S,T,hm,L,by omega,?_⟩
  intro i hi
  simpa only [mem_univ,true_and] using ht i hi

end Green27
