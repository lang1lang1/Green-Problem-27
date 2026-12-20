import Green27.Grouping

/-! The frequency bands, disjoint color classes and the estimates (10) and (11). -/

open Finset Real
open scoped Pointwise

namespace Green27.Grouping

open Green27.Walk

variable {L : Type*}

theorem assign (P : L → ℕ → Prop) (lo hi : ℕ) :
    ∃ color : L → ℕ, (∀ i, color i ∈ Ico lo hi → P i (color i)) ∧
      (∀ i, color i ∉ Ico lo hi → ∀ j ∈ Ico lo hi, ¬ P i j) := by
  classical
  have h : ∀ i, ∃ c, (c ∈ Ico lo hi → P i c) ∧ (c ∉ Ico lo hi → ∀ j ∈ Ico lo hi, ¬ P i j) := by
    intro i
    by_cases hh : ∃ j ∈ Ico lo hi, P i j
    · obtain ⟨j,hj,hp⟩ := hh
      exact ⟨j,fun _ => hp,fun hn => (hn hj).elim⟩
    · exact ⟨hi,by simp,fun _ j hj hp => hh ⟨j,hj,hp⟩⟩
  choose f hf hg using h
  exact ⟨f,hf,hg⟩

lemma inverse_sum (lo hi : ℕ) : (∑ j ∈ Ico lo hi, 1 / (2:ℝ)^j) ≤ 2 / (2:ℝ)^lo := by
  let f := fun j : ℕ => -(2/(2:ℝ)^j)
  by_cases h : lo ≤ hi
  · calc
      _ = ∑ j ∈ Ico lo hi, (f (j+1) - f j) := by
        apply sum_congr rfl
        intro j _
        unfold f
        rw [pow_succ]
        field_simp
        ring
      _ = f hi - f lo := sum_Ico_sub f h
      _ ≤ _ := by unfold f; linarith [show 0 ≤ 2/(2:ℝ)^hi by positivity]
  · rw [Ico_eq_empty_of_le (le_of_not_ge h), sum_empty]
    positivity

variable [Fintype L] [DecidableEq L]

def neighbors (I : Finset L) (table : Table L) (K t j : ℕ) (i : L) : Finset L :=
  univ.filter fun u => 2^j * K^2 ≤ (partners I table i u).card * t ∧
    (partners I table i u).card * t < 2 * 2^j * K^2

def many (I : Finset L) (table : Table L) (K t : ℕ) (D : ℝ) (i : L) (j : ℕ) : Prop :=
  I.card / (8*((2:ℝ)^j) ^ 2 * D) ≤ ((neighbors I table K t j i).card : ℝ)

/-- Partners that have at least one endpoint of multiplicity at or above the cutoff. -/
def high (I : Finset L) (table : Table L) (K t l : ℕ) (i : L) : Finset L :=
  (univ.filter fun u => 2^l * K^2 ≤ (partners I table i u).card * t).biUnion
    (partners I table i)

private lemma find_band {n K l top : ℕ} (hK : 0 < K) (hl : 2^l * K^2 ≤ n)
    (htop : n < 2^top * K^2) :
    ∃ j ∈ Ico l top, 2^j * K^2 ≤ n ∧ n < 2 * 2^j * K^2 := by
  have hp := pow_pos hK 2
  let m := n / K^2
  have hl' : 2^l ≤ m := (Nat.le_div_iff_mul_le hp).mpr hl
  have ht : m < 2^top := (Nat.div_lt_iff_lt_mul hp).mpr htop
  have hm : m ≠ 0 := ne_of_gt (lt_of_lt_of_le (pow_pos (by decide) _) hl')
  refine ⟨Nat.log 2 m, mem_Ico.mpr
    ⟨Nat.le_log_of_pow_le (by decide) hl', Nat.log_lt_of_lt_pow hm ht⟩,
    (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 2 hm), ?_⟩
  rw [← pow_succ']
  exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_pow_succ_log_self (by decide) m)

variable {I : Finset L} {table : Table L} {K t lo hi : ℕ} {D : ℝ}

private lemma rare_level (ht : 0 < t) (hD : 0 < D) (he : D*t = (K:ℝ)^2)
    (i : L) (j : ℕ) (h : ¬many I table K t D i j) :
    (((neighbors I table K t j i).biUnion (partners I table i)).card : ℝ) ≤
      I.card / 4 * (1/(2:ℝ)^j) := by
  have hh := lt_of_not_ge h
  have hu : ∀ u ∈ neighbors I table K t j i, ((partners I table i u).card : ℝ) ≤
      2 * (2:ℝ)^j * D := by
    intro u hu
    apply le_of_mul_le_mul_right _ (by exact_mod_cast ht : 0 < (t:ℝ))
    rw [mul_assoc _ D, he]
    exact_mod_cast (mem_filter.mp hu).2.2.le
  calc
    _ ≤ ((∑ u ∈ neighbors I table K t j i, (partners I table i u).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _ ∈ neighbors I table K t j i, 2 * (2:ℝ)^j * D := by
      rw [Nat.cast_sum]
      exact sum_le_sum hu
    _ = (neighbors I table K t j i).card * (2 * (2:ℝ)^j * D) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (I.card / (8*((2:ℝ)^j)^2 * D)) * (2 * (2:ℝ)^j * D) :=
      mul_le_mul_of_nonneg_right hh.le (by positivity)
    _ = _ := by field_simp; ring

/-- The geometric tail in (10). -/
theorem tail (hK : 0 < K) (ht : 0 < t) (hD : 0 < D) (he : D*t = (K:ℝ)^2)
    (i : L) (hmax : ∀ u, (partners I table i u).card * t < 2^hi * K^2)
    (hn : ∀ j ∈ Ico lo hi, ¬many I table K t D i j) (l : ℕ) (hl : lo ≤ l) :
    ((high I table K t l i).card : ℝ) ≤ I.card / (2 * (2:ℝ)^l) := by
  let B := fun j => (neighbors I table K t j i).biUnion (partners I table i)
  have hs : high I table K t l i ⊆ (Ico l hi).biUnion B := by
    intro a ha
    obtain ⟨u,hu,ha⟩ := mem_biUnion.mp ha
    obtain ⟨j,hj,hlo,hhi⟩ := find_band hK (mem_filter.mp hu).2 (hmax u)
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr
      ⟨u,mem_filter.mpr ⟨mem_univ _,hlo,hhi⟩,ha⟩⟩
  calc
    _ ≤ ((∑ j ∈ Ico l hi, (B j).card : ℕ) : ℝ) := Nat.cast_le.mpr
      ((card_le_card hs).trans card_biUnion_le)
    _ ≤ ∑ j ∈ Ico l hi, I.card / 4 * (1/(2:ℝ)^j) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro j hj
      exact rare_level ht hD he i j
        (hn j (mem_Ico.mpr ⟨hl.trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩))
    _ ≤ I.card / 4 * (2/(2:ℝ)^l) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (inverse_sum _ _) (by positivity)
    _ = _ := by ring


noncomputable def pieceSize (m : ℕ) (D : ℝ) (j : ℕ) :=
  ⌈(m:ℝ)/(D*((2:ℝ)^j)^3)⌉₊

def colorClass (I : Finset L) (color : L → ℕ) (j : ℕ) := I.filter (fun i => color i = j)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def primary (I : Finset L) (x : L → G) (table : Table L) (K t j : ℕ) :=
  signed (band I x table K t (2^j))

theorem per_level (x : L → G) (hI : 0 < I.card) (hD : 0 < D)
    (hM : Fintype.card L ≤ 3 * I.card) (j : ℕ) {A : Finset L} (hA : A ⊆ I)
    (h : ∀ i ∈ A, many I table K t D i j) :
    ∃ U, Blocks x (primary I x table K t j) A (pieceSize I.card D j) U ∧
      (U.card : ℝ) / ((2:ℝ)^j)^3 ≤ 24 * D * (1 / (2:ℝ)^j) + D / I.card * A.card := by
  have hF : ∀ i ∈ A, ∀ a ∈ neighbors I table K t j i,
      x i - x a ∈ primary I x table K t j ∧ x a - x i ∈ primary I x table K t j := by
    intro i hi a ha
    have hb : x i - x a ∈ band I x table K t (2^j) :=
      mem_image.mpr ⟨(i,a),mem_filter.mpr
        ⟨mem_product.mpr ⟨hA hi,mem_univ _⟩,(mem_filter.mp ha).2⟩,rfl⟩
    exact ⟨mem_insert_of_mem (mem_union_left _ hb),
      mem_insert_of_mem (mem_union_right _ (mem_neg.mpr ⟨_,hb,neg_sub _ _⟩))⟩
  have hm : 0 < (I.card : ℝ) := Nat.cast_pos.mpr hI
  let δ := I.card / (8*((2:ℝ)^j)^2*D)
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : 0 < pieceSize I.card D j := Nat.ceil_pos.mpr (by positivity)
  have hN : ∀ i ∈ A, δ ≤ ∑ _ ∈ neighbors I table K t j i, (1:ℝ) := by
    intro i hi
    simpa using (show δ ≤ ((neighbors I table K t j i).card : ℝ) from h i hi)
  obtain ⟨U,hU,hc⟩ := partition A univ (neighbors I table K t j) (fun _ => 1)
    δ hδ (fun _ _ => zero_le_one) (fun _ _ => subset_univ _) hN x x _ hF _ hb
  refine ⟨U,hU,?_⟩
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hc
  apply (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ ((2:ℝ)^j)^3)).trans
  rw [add_div]
  apply add_le_add
  · have hh : (Fintype.card L : ℝ) ≤ 3 * I.card := by exact_mod_cast hM
    apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hδ.le)
      (by positivity : 0 ≤ ((2:ℝ)^j)^3)).trans
    unfold δ
    exact le_of_eq (by field_simp; ring)
  · have he := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) A.card)
      (by positivity : 0 < I.card / (D*((2:ℝ)^j)^3)) (Nat.le_ceil _)
    apply (div_le_div_of_nonneg_right he (by positivity : 0 ≤ ((2:ℝ)^j)^3)).trans
    exact le_of_eq (by field_simp)

/-- A disjoint partition into primary levels with the weighted bound (11)
and the tail estimate for all inputs not assigned to a level. -/
theorem primary_groups (x : L → G) (hI : 0 < I.card) (hK : 0 < K)
    (ht : 0 < t) (hD : 0 < D) (he : D*t = (K:ℝ)^2)
    (hM : Fintype.card L ≤ 3 * I.card)
    (hmax : ∀ i ∈ I, ∀ u, (partners I table i u).card * t < 2^hi * K^2) (lo : ℕ) :
    ∃ (color : L → ℕ) (U : ℕ → Finset (Finset L)),
      (∀ j ∈ Ico lo hi,
        Blocks x (primary I x table K t j) (colorClass I color j) (pieceSize I.card D j) (U j)) ∧
      (∑ j ∈ Ico lo hi, ((U j).card : ℝ) / ((2:ℝ)^j)^3) ≤ 49 * D ∧
      ∀ i ∈ I, color i ∉ Ico lo hi → ∀ l ≥ lo,
        ((high I table K t l i).card : ℝ) ≤ I.card / (2 * (2:ℝ)^l) := by
  obtain ⟨f,hf,hg⟩ := assign (many I table K t D) lo hi
  have hper : ∀ j : ℕ, ∃ U, j ∈ Ico lo hi →
      Blocks x (primary I x table K t j) (colorClass I f j) (pieceSize I.card D j) U ∧
      (U.card : ℝ) / ((2:ℝ)^j)^3 ≤ 24 * D * (1 / (2:ℝ)^j) +
        D / I.card * (colorClass I f j).card := by
    intro j
    by_cases hj : j ∈ Ico lo hi
    · have hh : ∀ i ∈ colorClass I f j, many I table K t D i j := by
        intro i hi
        rw [← (mem_filter.mp hi).2] at hj ⊢
        exact hf i hj
      obtain ⟨U,hU,hb⟩ := per_level x hI hD hM j (filter_subset _ _) hh
      exact ⟨U,fun _ => ⟨hU,hb⟩⟩
    · exact ⟨∅,fun h => (hj h).elim⟩
  choose U hU using hper
  refine ⟨f,U,fun j hj => (hU j hj).1, ?_,
    fun i hi hn => tail hK ht hD he i (hmax i hi) (hg i hn)⟩
  apply (sum_le_sum (s := Ico lo hi) (fun j hj => (hU j hj).2)).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum]
  have hc : (∑ j ∈ Ico lo hi, (colorClass I f j).card) ≤ I.card := by
    unfold colorClass
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have hm : 0 < (I.card : ℝ) := Nat.cast_pos.mpr hI
  have hsum : (∑ j ∈ Ico lo hi, 1 / (2:ℝ)^j) ≤ 2 :=
    (inverse_sum lo hi).trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  apply (add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 24 * D))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity : 0 ≤ D / I.card))).trans
  rw [div_mul_cancel₀ _ hm.ne']
  linarith

end Green27.Grouping

