import Green27.GroupingMixed
import Green27.Summation

/-! Reindexing the primary pieces as a single finite, weighted alphabet. -/

open Finset Real
open scoped Pointwise

namespace Green27.Grouping
open Green27.Walk

variable {L P : Type*} [DecidableEq L] [Fintype P] {G : Type*}
  [AddCommGroup G] [DecidableEq G]

structure Family (x : L → G) (s : Finset ℕ) (F : ℕ → Finset G)
    (m : ℕ) (D : ℝ) (q : P → ℕ) (B : P → Finset L) (y : P → L) : Prop where
  level : ∀ a, q a ∈ s
  representative : ∀ a, y a ∈ B a
  disjoint : ∀ a b, a ≠ b → Disjoint (B a) (B b)
  size : ∀ a, (B a).card ≤ pieceSize m D (q a)
  mass : ∑ a, weight q a ≤ 49*D
  offsets : ∀ a, ∀ u ∈ B a, x u - x (y a) ∈ 4 • F (q a)

variable {s : Finset ℕ} {F : ℕ → Finset G} {I : Finset L} {x : L → G}
  {D : ℝ} {q : P → ℕ} {B : P → Finset L} {y : P → L} {m t : ℕ}

def index (s : Finset ℕ) (U : ℕ → Finset (Finset L)) : Finset (Σ _j : ℕ, Finset L) :=
  s.sigma U

theorem index_family {color : L → ℕ} {U : ℕ → Finset (Finset L)}
    (h : ∀ j ∈ s, Blocks x (F j) (colorClass I color j) (pieceSize I.card D j) (U j))
    (hm : (∑ j ∈ s, ((U j).card : ℝ) / ((2:ℝ)^j)^3) ≤ 49 * D) :
    ∃ y : ↥(index s U) → L,
      Family x s F I.card D (fun a => a.val.1) (fun a => a.val.2) y ∧
      (∀ i, (∃ a : ↥(index s U), i ∈ a.val.2) ↔ i ∈ I ∧ color i ∈ s) := by
  classical
  have hb : ∀ (a : ↥(index s U)), a.val.2.Nonempty := by
    rintro ⟨⟨j,B⟩,ha⟩
    obtain ⟨hj,hB⟩ := mem_sigma.mp ha
    exact (h j hj).positive B hB
  have hc : ∀ (a : ↥(index s U)) i, i ∈ a.val.2 → i ∈ I ∧ color i = a.val.1 := by
    rintro ⟨⟨j,B⟩,ha⟩ i hi
    obtain ⟨hj,hB⟩ := mem_sigma.mp ha
    have hm : i ∈ colorClass I color j := by
      rw [← (h j hj).cover]
      exact mem_biUnion.mpr ⟨B,hB,hi⟩
    exact mem_filter.mp hm
  let y (a : ↥(index s U)) := (hb a).choose
  have hy : ∀ a, y a ∈ a.val.2 := fun a => (hb a).choose_spec
  refine ⟨y,⟨fun a => (mem_sigma.mp a.property).1,hy,?_,?_,?_,?_⟩,?_⟩
  · intro a b hn
    apply disjoint_left.mpr
    intro i hi hi'
    have he := (hc a i hi).2.symm.trans (hc b i hi').2
    rcases a with ⟨⟨j,A⟩,ha⟩
    rcases b with ⟨⟨l,B⟩,hb⟩
    change j = l at he
    subst l
    obtain ⟨hj,hA⟩ := mem_sigma.mp ha
    have hB := (mem_sigma.mp hb).2
    have he : A ≠ B := fun h' => hn (Subtype.ext (by simp [h']))
    exact disjoint_left.mp ((h j hj).disjoint hA hB he) hi hi'
  · intro a
    obtain ⟨hj,hB⟩ := mem_sigma.mp a.property
    exact (h _ hj).size _ hB
  · let w := fun a : (Σ _j : ℕ, Finset L) => 1 / ((2:ℝ)^a.1)^3
    change (∑ a : ↥(index s U), w a.val) ≤ 49*D
    rw [univ_eq_attach, sum_attach, index, sum_sigma]
    apply le_trans _ hm
    exact sum_le_sum fun j _ => by simp [w, nsmul_eq_mul, div_eq_mul_inv]
  · intro a u hu
    obtain ⟨hj,hB⟩ := mem_sigma.mp a.property
    exact (h _ hj).differences _ hB _ hu _ (hy a)
  · intro i
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨hi,hj⟩ := hc a i ha
      exact ⟨hi,hj.symm ▸ (mem_sigma.mp a.property).1⟩
    · rintro ⟨hi,hj⟩
      have he : i ∈ colorClass I color (color i) := mem_filter.mpr ⟨hi,rfl⟩
      rw [← (h _ hj).cover] at he
      obtain ⟨A,hA,hx⟩ := mem_biUnion.mp he
      exact ⟨⟨⟨color i,A⟩,mem_sigma.mpr ⟨hj,hA⟩⟩,hx⟩

private lemma single_in_sum (V : ℕ → Finset G) (hz : ∀ j, 0 ∈ V j)
    (s : Finset ℕ) {j : ℕ} (hj : j ∈ s) : V j ⊆ ∑ a ∈ s, V a := by
  have hz' : ∀ u : Finset ℕ, (0:G) ∈ ∑ a ∈ u, V a := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [sum_insert ha]
      simpa using add_mem_add (hz a) ih
  rw [← add_sum_erase _ _ hj]
  exact subset_add_left _ (hz' _)

omit [DecidableEq L] in
lemma Family.higher_offsets (h : Family x s F m D q B y) (hz : ∀ j, 0 ∈ F j)
    {a : P} {j : ℕ} (hj : j ≤ q a) {u : L} (hu : u ∈ B a) :
    x u - x (y a) ∈ higher s F j :=
  single_in_sum (fun i => 4 • F i) (fun i => zero_mem_nsmul (hz i)) _
    (mem_filter.mpr ⟨h.level a,hj⟩) (h.offsets a u hu)

omit [DecidableEq L] in
lemma Family.real_size (h : Family x s F m D q B y) (hD : 0 < D)
    (hl : ∀ j ∈ s, D * ((2:ℝ)^j)^3 ≤ m) (a : P) :
    ((B a).card : ℝ) * ((2:ℝ)^(q a))^3 * D ≤ 2*m := by
  have hs : (B a).card ≤ ⌈(m:ℝ) / (D * ((2^(q a) : ℕ) : ℝ)^3)⌉₊ := by
    simpa only [pieceSize, Nat.cast_pow,Nat.cast_ofNat] using h.size a
  have hb : D * ((2^(q a) : ℕ) : ℝ)^3 ≤ m := by
    simpa using hl _ (h.level a)
  simpa using group_size hD (pow_pos (by decide : 0 < (2:ℕ)) (q a)) hs hb

omit [DecidableEq L] in
lemma Family.nat_size (h : Family x s F m D q B y) (hD : 0 < D)
    (hl : ∀ j ∈ s, D * ((2:ℝ)^j)^3 ≤ m) (ht : (m:ℝ) ≤ t * D) (a : P) :
    (B a).card * (2^(q a))^3 ≤ 2*t := by
  have hh : ((B a).card:ℝ) * ((2:ℝ)^(q a))^3 ≤ 2 * t := by
    apply le_of_mul_le_mul_right _ hD
    linarith [h.real_size hD hl a]
  exact_mod_cast hh

omit [DecidableEq L] in
lemma Family.cover_weight (h : Family x s F m D q B y) {n : ℕ}
    (hs : ∀ j ∈ s, j ≤ n) :
    (Fintype.card P:ℝ) ≤ 49 * D * ((2:ℝ)^n)^3 := by
  have he : ∀ a : P, 1 / ((2:ℝ)^n)^3 ≤ weight q a := by
    intro a
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hs _ (h.level a))) _)
  have hb := (sum_le_sum (s := univ) (fun a _ => he a)).trans h.mass
  rw [sum_const, nsmul_eq_mul, card_univ, ← mul_div_assoc, mul_one] at hb
  exact (div_le_iff₀ (by positivity : 0 < ((2:ℝ)^n)^3)).mp hb

end Green27.Grouping

