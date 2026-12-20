import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Independent vertex sampling for bipartite multigraphs

An edge has its own index, so different edges can have the same two
endpoints. Use a disjoint sum of the vertex sets even when both sides
are labeled by the same alphabet.
-/

noncomputable section
namespace Green27.Sampling
open Finset

variable {V W E : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {σ C D : ℝ}

def chosen (ω : V → Bool) : Finset V := univ.filter (fun v => ω v = true)

def mass (σ : ℝ) (ω : V → Bool) : ℝ :=
  ∏ v, if ω v then σ else 1-σ

omit [DecidableEq V] in
theorem mass_nonneg (hs : 0 ≤ σ) (hs' : σ ≤ 1) (ω : V → Bool) : 0 ≤ mass σ ω := by
  apply prod_nonneg
  intro i _
  split <;> linarith

omit [DecidableEq V] in
theorem mass_total (σ : ℝ) (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ ω : V → Bool, mass σ ω = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : V) (v : Bool) => if v then σ else 1-σ)]
  simp

private def flag (S : Finset V) (ω : V → Bool) : ℝ := if S ⊆ chosen ω then 1 else 0

/-- Every prescribed set of coordinates is selected with the product probability. -/
theorem all_chosen (σ : ℝ) (S : Finset V) :
    ∑ ω : V → Bool, mass σ ω * (if S ⊆ chosen ω then (1:ℝ) else 0) = σ ^ S.card := by
  let f (v : V) (a : Bool) : ℝ := if a then σ else if v ∈ S then 0 else 1-σ
  have hw (ω : V → Bool) :
      mass σ ω * (if S ⊆ chosen ω then (1:ℝ) else 0) = ∏ i, f i (ω i) := by
    by_cases h : S ⊆ chosen ω
    · rw [ite_eq_left h,mul_one]
      apply prod_congr rfl
      intro v _
      by_cases hv : v ∈ S
      · have hd := (mem_filter.mp (h hv)).2
        simp [hd, f]
      · simp [f,hv]
    · rw [ite_eq_right h,mul_zero]
      obtain ⟨v,hv,hn⟩ := not_subset.mp h
      have hn' : ω v ≠ true := fun e => hn (mem_filter.mpr ⟨mem_univ _, e⟩)
      exact (prod_eq_zero (mem_univ v) (by simp [f,hv,hn'])).symm
  rw [sum_congr rfl (fun ω _ => hw ω),← Fintype.prod_sum f]
  have he (i : V) : ∑ a, f i a = if i ∈ S then σ else 1 := by
    rw [Fintype.sum_bool]
    by_cases h : i ∈ S <;> simp [f,h]
  rw [prod_congr rfl (fun i _ => he i),prod_ite_mem _ S (fun _ => σ),univ_inter,prod_const]

theorem expected_card (σ : ℝ) (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ ω : V → Bool, mass σ ω * (chosen ω).card = σ * Fintype.card V := by
  have he (ω : V → Bool) : ((chosen ω).card : ℝ) =
      ∑ i : V, (if ({i} : Finset V) ⊆ chosen ω then (1:ℝ) else 0) := by
    simp [chosen, singleton_subset_iff, sum_boole]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  have hs (i : V) := all_chosen σ ({i} : Finset V)
  rw [sum_congr rfl (fun i _ => hs i)]
  simp [mul_comm]

structure Graph (E V W : Type*) where
  edges : Finset E
  left : E → V
  right : E → W

namespace Graph

def ends (g : Graph E V W) (e : E) : Finset (V ⊕ W) :=
  {.inl (g.left e), .inr (g.right e)}

def count (g : Graph E V W) (M : Finset (V ⊕ W)) : ℕ :=
  (g.edges.filter fun e => g.ends e ⊆ M).card

structure Regular (g : Graph E V W) (σ C D : ℝ) : Prop where
  nonempty : g.edges.Nonempty
  left_degree : ∀ v, ((g.edges.filter (g.left · = v)).card : ℝ) ≤ C * σ * g.edges.card
  right_degree : ∀ w, ((g.edges.filter (g.right · = w)).card : ℝ) ≤ C * σ * g.edges.card
  parallel : ∀ v w, ((g.edges.filter (fun e => g.left e = v ∧ g.right e = w)).card : ℝ)
    ≤ D * σ^2 * g.edges.card

omit [Fintype V] [Fintype W] in
theorem ends_card (g : Graph E V W) (e : E) : (g.ends e).card = 2 := by
  unfold ends
  exact card_pair (by simp)

private theorem score (g : Graph E V W) (ω : V ⊕ W → Bool) :
    (g.count (chosen ω) : ℝ) = ∑ e ∈ g.edges, flag (g.ends e) ω := by
  simp only [count,flag,sum_boole]

theorem first_moment (g : Graph E V W) (σ : ℝ) :
    ∑ ω : V ⊕ W → Bool, mass σ ω * g.count (chosen ω) = (g.edges.card:ℝ) * σ^2 := by
  simp_rw [score, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ g.edges, σ^2 := sum_congr rfl (fun i _ => by
      rw [← ends_card g i]; exact all_chosen σ _)
    _ = _ := by simp

private theorem flag_mul (S T : Finset V) (ω : V → Bool) :
    flag S ω * flag T ω = flag (S ∪ T) ω := by
  by_cases hs : S ⊆ chosen ω <;> by_cases ht : T ⊆ chosen ω <;>
    simp [flag,union_subset_iff,hs,ht]

omit [Fintype V] [Fintype W] in
private theorem overlap (g : Graph E V W) (i j : E) (hs : 0 ≤ σ) :
    σ ^ (g.ends i ∪ g.ends j).card ≤ σ^4 +
      (if g.left j = g.left i then σ^3 else 0) +
      (if g.right j = g.right i then σ^3 else 0) +
      (if g.left j = g.left i ∧ g.right j = g.right i then σ^2 else 0) := by
  by_cases hl : g.left j = g.left i <;> by_cases hr : g.right j = g.right i
  · rw [ite_eq_left hl, ite_eq_left hr, ite_eq_left ⟨hl,hr⟩]
    have h : g.ends j = g.ends i := by simp [ends,hl,hr]
    rw [h,union_idempotent,ends_card]
    linarith [show 0 ≤ σ^3 by positivity,show 0 ≤ σ^4 by positivity]
  · have he : (g.ends i ∪ g.ends j).card = 3 := by
      simp [ends, hl, insert_union, singleton_union]
      exact card_pair (fun e => hr (Sum.inr.inj e.symm))
    simp only [he,hl,hr,ite_true,ite_false,and_false]
    linarith [show 0 ≤ σ^4 by positivity]
  · have he : (g.ends i ∪ g.ends j).card = 3 := by
      simp [ends, hr, hl, insert_union]
    simp only [he,hr,hl,ite_true,ite_false,false_and]
    linarith [show 0 ≤ σ^4 by positivity]
  · have he : (g.ends i ∪ g.ends j).card = 4 := by
      simp [ends, hl,insert_union,singleton_union]
      exact card_pair (fun e => hr (Sum.inr.inj e.symm))
    simp [he,hl,hr]

variable {g : Graph E V W}

omit [Fintype V] [Fintype W] in
private theorem Regular.row_bound (h : g.Regular σ C D) (hs : 0 ≤ σ) (i : E) :
    ∑ j ∈ g.edges, σ ^ (g.ends i ∪ g.ends j).card ≤
      (1+2*C+D) * g.edges.card * σ^4 := by
  have hl := mul_le_mul_of_nonneg_right (h.left_degree (g.left i)) (pow_nonneg hs 3)
  have hr := mul_le_mul_of_nonneg_right (h.right_degree (g.right i)) (pow_nonneg hs 3)
  have hp := mul_le_mul_of_nonneg_right (h.parallel (g.left i) (g.right i)) (pow_nonneg hs 2)
  refine (sum_le_sum (fun j _ => overlap g i j hs)).trans ?_
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  linarith

theorem Regular.second_moment (h : g.Regular σ C D) (hs : 0 ≤ σ) :
    ∑ ω : V ⊕ W → Bool, mass σ ω * (g.count (chosen ω) : ℝ)^2 ≤
      (1+2*C+D) * ((g.edges.card:ℝ)*σ^2)^2 := by
  simp_rw [score,sq (∑ _ ∈ g.edges, _),sum_mul_sum, flag_mul,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ g.edges, (1+2*C+D) * g.edges.card * σ^4 := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      refine le_trans ?_ (h.row_bound hs i)
      exact le_of_eq (sum_congr rfl fun j _ => all_chosen _ _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- Lemma 5.1 with explicit constants for the two degree assumptions. -/
theorem Regular.hit_probability (h : g.Regular σ C D) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) :
    1 / (1+2*C+D) ≤ ∑ ω : V ⊕ W → Bool, mass σ ω *
      (if 0 < g.count (chosen ω) then (1:ℝ) else 0) := by
  let K := 1+2*C+D
  let m := (g.edges.card:ℝ) * σ^2
  have hp : 0 < K := by unfold K; positivity
  have he : 0 < (g.edges.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
  have hm : 0 < m := by unfold m; positivity
  have hpt (x : ℕ) : (2*(K*m))*x ≤ (x:ℝ)^2 +
      (K*m)^2 * (if 0 < x then (1:ℝ) else 0) := by
    by_cases hx : 0 < x
    · rw [ite_eq_left hx]
      linarith [sq_nonneg ((x:ℝ)-K*m)]
    · rw [Nat.eq_zero_of_not_pos hx]
      simp
  have hsum := sum_le_sum (s := univ)
    (fun (ω : V ⊕ W → Bool) _ => mul_le_mul_of_nonneg_left
      (hpt (g.count (chosen ω))) (mass_nonneg hs.le hs' ω))
  simp only [mul_add, mul_left_comm (mass σ _) (2 * (K*m)),
    mul_left_comm (mass σ _) ((K*m)^2),sum_add_distrib,← mul_sum] at hsum
  rw [first_moment] at hsum
  have h2 : (∑ ω : V ⊕ W → Bool, mass σ ω * (g.count (chosen ω) : ℝ)^2) ≤
      K * m^2 := h.second_moment hs.le
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_left _ (show 0 < K*m^2 by positivity)
  change 2*(K*m)*m ≤ _ at hsum
  linarith only [hsum,h2]

theorem Regular.miss_probability (h : g.Regular σ C D) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∑ ω : V ⊕ W → Bool, mass σ ω * (if g.count (chosen ω) = 0 then (1:ℝ) else 0)
      ≤ 1 - 1/(1+2*C+D) := by
  have he : (∑ ω : V ⊕ W → Bool, mass σ ω * (if g.count (chosen ω) = 0 then (1:ℝ) else 0)) +
      (∑ ω : V ⊕ W → Bool, mass σ ω * (if 0 < g.count (chosen ω) then (1:ℝ) else 0)) = 1 := by
    rw [← sum_add_distrib]
    conv_rhs => rw [← mass_total σ (V ⊕ W)]
    refine sum_congr rfl (fun ω _ => ?_)
    by_cases ha : g.count (chosen ω) = 0
    · simp [ha]
    · simp [ha,Nat.pos_of_ne_zero ha]
  linarith only [he,h.hit_probability hs hs' hC hD]

omit [Fintype V] [Fintype W] in
theorem count_mono (g : Graph E V W) {A B : Finset (V ⊕ W)} (h : A ⊆ B) :
    g.count A ≤ g.count B := by
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans h⟩

end Graph

section Simultaneous

variable {I : Type*} (g : I → Graph E V W) (A : Finset I)

/-- Tests for which the common sample contains no complete edge. -/
def missed (M : Finset (V ⊕ W)) := A.filter fun i => (g i).count M = 0

private theorem mean_missed (hg : ∀ i ∈ A, (g i).Regular σ C D)
    (hs : 0 < σ) (hs' : σ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∑ ω : V ⊕ W → Bool, mass σ ω * (missed g A (chosen ω)).card ≤
      (1 - 1/(1+2*C+D)) * A.card := by
  have he (ω : V ⊕ W → Bool) :
      ((missed g A (chosen ω)).card:ℝ) =
        ∑ i ∈ A, if (g i).count (chosen ω) = 0 then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun i hi => (hg i hi).miss_probability hs hs' hC hD)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem one_sample (hg : ∀ i ∈ A, (g i).Regular σ C D)
    (hs : 0 < σ) (hs' : σ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (penalty : ℝ) (hl : 0 ≤ penalty) :
    ∃ M : Finset (V ⊕ W), (M.card:ℝ) + penalty * (missed g A M).card ≤
      σ * Fintype.card (V ⊕ W) + penalty * ((1-1/(1+2*C+D))*A.card) := by
  let f (ω : V ⊕ W → Bool) := ((chosen ω).card:ℝ) + penalty * (missed g A (chosen ω)).card
  let U := σ * Fintype.card (V ⊕ W) + penalty * ((1-1/(1+2*C+D))*A.card)
  have hmean : ∑ ω, mass σ ω * f ω ≤ U := by
    simp only [f,mul_add,mul_left_comm (mass σ _) penalty,sum_add_distrib,← mul_sum]
    rw [expected_card]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (mean_missed g A hg hs hs' hC hD) hl) _
  by_contra! hh
  have hpos : ∃ ω : V ⊕ W → Bool, 0 < mass σ ω := by
    by_contra! h
    have ht := sum_nonpos (s := univ) (fun ω _ => h ω)
    rw [mass_total] at ht
    norm_num at ht
  obtain ⟨w,hw⟩ := hpos
  have hlt (ω : V ⊕ W → Bool) : U < f ω := hh (chosen ω)
  have he : ∑ ω, mass σ ω * U < ∑ ω, mass σ ω * f ω :=
    sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hlt ω).le
      (mass_nonneg hs.le hs' ω)) ⟨w,mem_univ _,mul_lt_mul_of_pos_left (hlt w) hw⟩
  rw [← sum_mul,mass_total,one_mul] at he
  exact he.not_ge hmean

private theorem repeat_sampling (hg : ∀ i ∈ A, (g i).Regular σ C D)
    (hs : 0 < σ) (hs' : σ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (penalty : ℝ) (hl : 0 ≤ penalty) (k : ℕ) :
    ∃ M : Finset (V ⊕ W), (M.card:ℝ) + penalty * (missed g A M).card ≤
      k * (σ * Fintype.card (V ⊕ W)) + penalty * (1-1/(1+2*C+D))^k*A.card := by
  induction k generalizing A with
  | zero =>
    refine ⟨∅, ?_⟩
    have hle : ((missed g A ∅).card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_filter_le _ _)
    simpa using mul_le_mul_of_nonneg_left hle hl
  | succ k ih =>
    let q := 1-1/(1+2*C+D)
    have hq : 0 ≤ q := sub_nonneg.mpr (div_le_self zero_le_one (by linarith))
    obtain ⟨M,hM⟩ := one_sample g A hg hs hs' hC hD (penalty*q^k) (by positivity)
    obtain ⟨S,hS⟩ := ih (missed g A M) (fun i hi => hg i (mem_filter.mp hi).1)
    refine ⟨M ∪ S, ?_⟩
    have hsub : missed g A (M ∪ S) ⊆ missed g (missed g A M) S := by
      intro i hi
      obtain ⟨hi',hc⟩ := mem_filter.mp hi
      have h1 := (g i).count_mono (show M ⊆ M ∪ S from subset_union_left)
      have h2 := (g i).count_mono (show S ⊆ M ∪ S from subset_union_right)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi',by omega⟩,by omega⟩
    have hcard : ((M ∪ S).card:ℝ) ≤ M.card + (S.card : ℝ) := by
      exact_mod_cast card_union_le M S
    have hmiss := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hl
    rw [Nat.cast_succ,pow_succ]
    unfold q at hM
    linarith only [hM,hS,hcard,hmiss]

/-- A single pair of samples works for every test, with explicit cardinality.
The two sides are kept disjoint by the coproduct even if V and W coincide. -/
theorem simultaneous (hg : ∀ i ∈ A, (g i).Regular σ C D)
    (hs : 0 < σ) (hs' : σ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {k : ℕ} (hk : 0 < k) (hsmall : (1 - 1/(1+2*C+D))^k * A.card < 1/2) :
    ∃ M : Finset (V ⊕ W), (M.card:ℝ) ≤ 2*k*(σ*Fintype.card (V ⊕ W)) ∧
      ∀ i ∈ A, ∃ e ∈ (g i).edges, (g i).ends e ⊆ M := by
  rcases A.eq_empty_or_nonempty with rfl|hne
  · exact ⟨∅,by simp; positivity,by simp⟩
  obtain ⟨i,hi⟩ := hne
  obtain ⟨e,_⟩ := (hg i hi).nonempty
  have hv : 0 < Fintype.card (V ⊕ W) :=
    Fintype.card_pos_iff.mpr ⟨.inl ((g i).left e)⟩
  let B := 2*(k:ℝ)*(σ*Fintype.card (V ⊕ W))
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨M,hM⟩ := repeat_sampling g A hg hs hs' hC hD B hB.le k
  have hlt : (M.card:ℝ) + B*(missed g A M).card < B := by
    have hh := mul_lt_mul_of_pos_left hsmall hB
    have he : (k:ℝ)*(σ*Fintype.card (V ⊕ W)) = B/2 := by unfold B; ring
    linarith only [hM,hh,he]
  refine ⟨M, (le_add_of_nonneg_right (show 0 ≤ B*(missed g A M).card by positivity)).trans hlt.le,
    ?_⟩
  intro j hj
  by_contra! h
  have h0 : (g j).count M = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun e he => (h e (mem_filter.mp he).1) (mem_filter.mp he).2
  have hr : 1 ≤ ((missed g A M).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (missed g A M).Nonempty from ⟨j,mem_filter.mpr ⟨hj,h0⟩⟩)
  linarith [le_mul_of_one_le_right hB.le hr, Nat.cast_nonneg (α:=ℝ) M.card]

/-- Logarithmically many repetitions suffice, uniformly over the family. -/
theorem simultaneous_log (hg : ∀ i ∈ A, (g i).Regular σ C D)
    (hs : 0 < σ) (hs' : σ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ M : Finset (V ⊕ W),
      (M.card:ℝ) ≤ 2*((1+2*C+D)*Real.log (2*A.card+2)+1)*(σ*Fintype.card (V ⊕ W)) ∧
      ∀ i ∈ A, ∃ e ∈ (g i).edges, (g i).ends e ⊆ M := by
  let K := 1+2*C+D
  let z := 2*(A.card:ℝ)+2
  let k := ⌈K * Real.log z⌉₊
  have hK : 0 < K := by unfold K; positivity
  have hz : 1 < z := by unfold z; have := Nat.cast_nonneg (α:=ℝ) A.card; linarith
  have hlog := Real.log_pos hz
  have hq : 0 ≤ 1 - 1/K := sub_nonneg.mpr (div_le_self zero_le_one (by unfold K; linarith))
  have hq' : 1-1/K ≤ Real.exp (-(1/K)) := by linarith [Real.add_one_le_exp (-(1/K))]
  have hle : (1-1/K)^k ≤ z⁻¹ := by
    refine (pow_le_pow_left₀ hq hq' k).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_log (lt_trans zero_lt_one hz), ← Real.exp_neg,
      Real.exp_le_exp]
    have hh : K * Real.log z ≤ (k:ℝ) := Nat.le_ceil _
    rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,mul_one,le_div_iff₀ hK,mul_comm]
    exact hh
  have hsmall : (1-1/K)^k*A.card < 1/2 := by
    refine (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans_lt ?_
    rw [inv_mul_lt_iff₀ (by linarith : 0 < z)]
    unfold z
    linarith
  obtain ⟨M,hM,hh⟩ := simultaneous g A hg hs hs' hC hD
    (show 0 < k from Nat.ceil_pos.mpr (by positivity)) hsmall
  refine ⟨M,hM.trans ?_,hh⟩
  have hceil : (k:ℝ) < K*Real.log z+1 := Nat.ceil_lt_add_one (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil.le (by norm_num)) (by positivity)

end Simultaneous
end Green27.Sampling
