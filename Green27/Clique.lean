import Green27.CliqueReduction
import Green27.CliqueCalc

/-!
# A bound for hereditary families and sumsets of diagonal sets

The support of each multiset in a hereditary family is a clique of
the graph of its two-term multisets. Counting the multisets directly
makes the induction apply even when not every clique is a support.
-/

open scoped Pointwise
namespace Green27

namespace Clique

variable {ι : Type*} [DecidableEq ι] {F : Finset (Multiset ι)} {b : ℕ}

private theorem light_vertex (hf : Hereditary F)
    (hn : ∀ i ∈ vertices F, (neighbors F i).Nonempty)
    (hs : inv b (lowLevels F).card < ∑ i ∈ vertices F, weight b F i) :
    ∃ i ∈ vertices F, weight b F i + degree b F i ≤ inv b (lowLevels F).card := by
  let u := inv b (lowLevels F).card
  have ha : (0:ℝ) < alpha b := by unfold alpha; split <;> norm_num
  have hu : 0 ≤ u := inv_nonneg _ _
  have htotal : ∑ i ∈ vertices F, (2 * (cost F i : ℝ) + (neighbors F i).card) ≤
      2 * ((lowLevels F).card : ℝ) := by exact_mod_cast degree_bound hf
  have he : u * (u + alpha b) = 2 * ((lowLevels F).card : ℝ) := by
    have hq : quad b u = _ := quad_inv _ _
    unfold quad at hq
    linarith
  by_contra! h
  have hsum : (∑ i ∈ vertices F, weight b F i) * (u + alpha b) ≤
      2 * ((lowLevels F).card : ℝ) := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum ?_) htotal
    intro i hi
    refine le_trans ?_ (local_degree (hn i hi) b)
    exact mul_le_mul_of_nonneg_left
      (by rw [add_comm (degree b F i)]; exact add_le_add_left (h i hi).le _)
      (weight_nonneg _ _ _)
  have ht := mul_lt_mul_of_pos_right hs (add_pos_of_nonneg_of_pos hu ha)
  exact ht.not_ge (hsum.trans he.ge)

private theorem remove_light {i : ι} (hf : Hereditary F)
    (hn : ∀ j ∈ vertices F, (neighbors F j).Nonempty)
    (hs : inv b (lowLevels F).card < ∑ j ∈ vertices F, weight b F j)
    (hi : weight b F i + degree b F i ≤ inv b (lowLevels F).card) :
    threshold b ≤ (lowLevels (avoid F i)).card := by
  have hns : ¬ vertices F ⊆ insert i (neighbors F i) := by
    intro hsub
    apply hs.not_ge
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => weight_nonneg b F j)
    rw [Finset.sum_insert (self_not_neighbor _ _)] at hle
    exact hle.trans hi
  obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hns
  have hji : j ≠ i := fun e => hj' (Finset.mem_insert.mpr (.inl e))
  have hnj : j ∉ neighbors F i := fun h => hj' (Finset.mem_insert.mpr (.inr h))
  obtain ⟨k, hk⟩ := hn _ hj
  have hki : k ≠ i := by
    rintro rfl
    exact hnj (neighbor_symm hk)
  exact (threshold_limits b).2.trans (edge_size (avoid_hereditary hf i)
    (retained_edge hk hji hki))

private theorem isolated_step {i : ι} (hb : 2 ≤ b) (hf : Hereditary F) (hc : Bounded b F)
    (hi : i ∈ vertices F) (he : neighbors F i = ∅)
    (hm : threshold b ≤ (lowLevels (avoid F i)).card)
    (ih : ((avoid F i).card : ℝ) ≤ bound b (lowLevels (avoid F i)).card) :
    (F.card : ℝ) ≤ bound b (lowLevels F).card := by
  have hin := isolated_card hf hc he
  rw [split_card F i,Nat.cast_add,delete_cost hf hi,he,Finset.card_empty,Nat.add_zero]
  refine le_trans (add_le_add ih (Nat.cast_le.mpr hin)) ?_
  rcases cost_cases F i with ht|ht
  · rw [ht,capacity,ite_eq_left ht]
    simpa using isolated_one hb hm
  · have hb' : b ≠ 2 := by
      intro eq
      subst b
      exact hc.no_double i (cost_two.mp ht)
    have hc1 : cost F i ≠ 1 := by omega
    rw [ht,capacity,ite_eq_right hc1,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    exact isolated_two (by omega) hm

/-- Weighted clique inequality for the hereditary family used in Section 8. -/
theorem hereditary_bound (hb : 2 ≤ b) (hf : Hereditary F) (hc : Bounded b F)
    (hl : threshold b ≤ (lowLevels F).card) : (F.card : ℝ) ≤ bound b (lowLevels F).card := by
  generalize he : (lowLevels F).card = L at hl ⊢
  induction L using Nat.strong_induction_on generalizing F with
  | h L ih =>
    rcases hl.eq_or_lt with heq|hlt
    · rw [← heq, bound_base hb]
      have hsmall := small_family hb hf hc (he.trans heq.symm)
      split <;> split at hsmall <;> first | contradiction | exact_mod_cast hsmall
    subst L
    have next_le (i : ι) (hi : i ∈ vertices F)
        (hm : threshold b ≤ (lowLevels (avoid F i)).card) :
        ((avoid F i).card : ℝ) ≤ bound b (lowLevels (avoid F i)).card := by
      have hlt' : (lowLevels (avoid F i)).card < (lowLevels F).card := by
        rw [delete_cost hf hi]
        have := cost_cases F i
        omega
      exact ih _ hlt' (avoid_hereditary hf i) (hc.avoid i) rfl hm
    by_cases hiso : ∃ i ∈ vertices F, neighbors F i = ∅
    · obtain ⟨i,hi,he,hm⟩ := isolated_exists hb hf hc hlt hiso
      exact isolated_step hb hf hc hi he hm (next_le i hi hm)
    have hn : ∀ i ∈ vertices F, (neighbors F i).Nonempty :=
      fun i hi => Finset.nonempty_iff_ne_empty.mpr fun h => hiso ⟨i,hi,h⟩
    rcases le_or_gt (∑ i ∈ vertices F, weight b F i) (inv b (lowLevels F).card) with hs|hs
    · refine le_trans (Nat.cast_le.mpr (family_bound hf hc)) ?_
      exact (product_bound hb F _).trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ b by omega)) hs)
    obtain ⟨i, hi, hsize⟩ := light_vertex hf hn hs
    have hm := remove_light hf hn hs hsize
    rw [split_card F i,Nat.cast_add]
    refine le_trans (add_le_add (next_le i hi hm) (through_real_bound hb hf hc i)) ?_
    exact step hb hm hlt (weight_nonneg _ _ _) (weight_le _ _ _)
      (fun e => by subst b; exact binary_weight _ _) (degree_nonneg _ _ _)
      hsize (deletion_bound hf hi (hn _ hi) b)

private theorem threshold_of_large (hf : Hereditary F) (hc : Bounded b F)
    (hlarge : 3 < F.card) : threshold b ≤ (lowLevels F).card := by
  by_contra! hl
  have hlt : (lowLevels F).card ≤ 2 := by have := threshold_limits b; omega
  have hs : ∀ i, ({i,i} : Multiset ι) ∉ F := by
    intro i hi
    have hvi : i ∈ vertices F := mem_vertices.mpr ⟨_,hi,by simp⟩
    rw [delete_cost hf hvi,cost_two.mpr hi] at hl
    by_cases he : b = 2
    · subst b; exact hc.no_double i hi
    rw [threshold,ite_eq_right he] at hl
    omega
  have hsub : F ⊆ insert 0 (lowLevels F) := by
    intro s hm
    by_cases h0 : s = 0
    · exact Finset.mem_insert.mpr (.inl h0)
    have hp : s.card ≠ 0 := fun h => h0 (Multiset.card_eq_zero.mp h)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
      ⟨hm,by omega,short_if_simple hf (by omega) hs hm⟩))
  have hd := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 _)
  omega

theorem logb_bound (hb : 2 ≤ b) (hf : Hereditary F) (hc : Bounded b F)
    (hlarge : 3 < F.card) : quad b (Real.logb b F.card) ≤ ((lowLevels F).card : ℝ) := by
  have h := hereditary_bound hb hf hc (threshold_of_large hf hc hlarge)
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hf' : (1 : ℝ) ≤ F.card := by exact_mod_cast (show 1 ≤ F.card by omega)
  have hle := Real.logb_le_logb_of_le hb' (lt_of_lt_of_le zero_lt_one hf') h
  rw [bound, Real.logb_rpow (lt_trans zero_lt_one hb') hb'.ne'] at hle
  have ha : (0:ℝ) < alpha b := by unfold alpha; split <;> norm_num
  have hn := Real.logb_nonneg hb' hf'
  rw [← quad_inv b (lowLevels F).card]
  unfold quad
  nlinarith

end Clique

section Prime
open Clique
variable {p b : ℕ} [Fact p.Prime]

private theorem shifted_sumset_card {G : Type*} [AddCommGroup G] [DecidableEq G]
    {C A : Finset G} (hca : C ⊆ A) (a : G) :
    (C.image (· - a) + C.image (· - a)).card ≤ (A+A).card := by
  have hs : C.image (· - a) + C.image (· - a) ⊆ (A+A).image (· - (a+a)) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_,Finset.add_mem_add (hca hr) (hca hs), by abel⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

/-- Lower bound for M_b(p) in Theorem 8.1, with no size restriction on A. -/
theorem Diagonal.sumset_lower {A : Finset (ZMod p)} (h : Diagonal b A)
    (ha : A.Nonempty) (hb : 2 ≤ b) (hp : 3 < p) :
    1 + Real.logb b p * (Real.logb b p + alpha b) / 2 ≤ ((A+A).card : ℝ) := by
  obtain ⟨D,hd,hm⟩ := h.minimal_subset ha
  obtain ⟨a,ha'⟩ := hm.1
  let C := D.image (· - a)
  have h0 : 0 ∈ C := Finset.mem_image.mpr ⟨a,ha',sub_self _⟩
  have hc := hm.translate a
  have hall := hc.2.1.prime_closure h0
  obtain ⟨f,hf⟩ := hc.canonical h0 hb
  have hcard : (canonicalFamily f).card = p :=
    (hf.family_card hall).trans (ZMod.card p)
  have hlow := hf.lowLevels_card hall h0
  have hq := logb_bound hb (hf.family_hereditary hall) (hf.family_count_lt hall)
    (by rwa [hcard])
  rw [hcard,quad] at hq
  have hbound : (lowLevels (canonicalFamily f)).card + 1 ≤ (A+A).card :=
    hlow.le.trans (shifted_sumset_card hd a)
  have hs : ((lowLevels (canonicalFamily f)).card:ℝ)+1 ≤ ((A+A).card : ℝ) := by
    exact_mod_cast hbound
  linarith

/-- The ternary sumset inequality in Corollary 8.2. -/
theorem Ternary.sumset_lower {C : Finset (ZMod p)} (h : Ternary C)
    (ha : C.Nonempty) (hp : 3 < p) :
    (Real.logb 3 p + 1) * (Real.logb 3 p + 2) / 2 ≤ ((C+C).card : ℝ) := by
  have he := h.diagonal.sumset_lower ha (by decide) hp
  norm_num [alpha] at he
  linarith

end Prime

end Green27
