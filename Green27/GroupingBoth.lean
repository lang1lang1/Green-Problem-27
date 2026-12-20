import Green27.GroupingOffsets

/-! Partition of the inputs having two grouped outputs, in the absence
of a common partner set. -/

open Finset Real
open scoped Pointwise

namespace Green27.Grouping
open Green27.Walk

variable {L P : Type*} [DecidableEq L] [DecidableEq P]
  {I R T : Finset L} {g : L → P} {q : P → ℕ} {B : P → Finset L}
  {table : Table L} {d K lo hi : ℕ} {D Δ : ℝ} {S : Finset P}
  {G : Type*} [AddCommGroup G] [DecidableEq G] {x : L → G} {y : P → L}
  {F : ℕ → Finset G} {s : Finset ℕ} {E H M : Finset G}

lemma allowance_neg (he : -E = E) (hh : -H = H) :
    -allowance E M H = allowance E M H := by
  rw [allowance,neg_add,neg_add,← neg_nsmul,← neg_nsmul,he,hh,signed_neg]

private lemma group_targets (A : Finset P) (x : L → G) (u : P → G)
    (h : ∀ i ∈ T, ∃ N ⊆ A, Δ ≤ (N.card:ℝ) ∧ ∀ a ∈ N, x i - u a ∈ H)
    (hp : 0 < Δ) (hs : -H = H) :
    ∃ U, Blocks x H T (T.card+1) U ∧ (U.card:ℝ) ≤ A.card/Δ + 1 := by
  classical
  choose! N hn hd ho using h
  have he : ∀ i ∈ T, ∀ a ∈ N i, x i - u a ∈ H ∧ u a - x i ∈ H := by
    intro i hi a ha
    exact ⟨ho i hi a ha,by rw [← neg_sub,← hs]; exact neg_mem_neg (ho i hi a ha)⟩
  have hw : ∀ i ∈ T, Δ ≤ ∑ _ ∈ N i, (1:ℝ) := fun i hi => by simpa using hd i hi
  obtain ⟨U,hu,hc⟩ := partition T A N (fun _ => 1) Δ hp (fun _ _ => zero_le_one)
    hn hw x u H he (T.card+1) (Nat.succ_pos _)
  refine ⟨U,hu,hc.trans ?_⟩
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add le_rfl ((div_le_one (by positivity)).mpr (by simp))

variable [Fintype P]

omit [DecidableEq P] [DecidableEq L] in
theorem Family.level_count (h : Family x s F I.card D q B y) (k : ℕ) :
    (((univ.filter (fun a => q a = k)).card):ℝ) ≤ 49*D*((2:ℝ)^k)^3 := by
  let A := univ.filter (fun a => q a = k)
  rw [← div_le_iff₀ (by positivity)]
  calc
    (A.card:ℝ) / ((2:ℝ)^k)^3 = ∑ _a ∈ A, 1 / ((2:ℝ)^k)^3 := by
      simp [nsmul_eq_mul,div_eq_mul_inv]
    _ = ∑ a ∈ A, weight q a := by
      exact sum_congr rfl (fun a ha => by rw [weight,(mem_filter.mp ha).2])
    _ ≤ ∑ a, weight q a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (by intros; unfold weight; positivity)
    _ ≤ _ := h.mass

omit [DecidableEq P] in
lemma Family.group_names (fam : Family x s F I.card D q B y) (hd : 1 ≤ D)
    (k : ℕ) (h : ∀ i ∈ T, ∃ z ∈ levelNames x y q k, x i - z ∈ H)
    (hs : -H = H) :
    ∃ U, Blocks x H T (T.card+1) U ∧ (U.card:ℝ) ≤ 100*D*((2:ℝ)^k)^3 := by
  have he : ∀ i ∈ T, ∃ N ⊆ levelNames x y q k, (1:ℝ) ≤ N.card ∧ ∀ z ∈ N, x i - id z ∈ H := by
    intro i hi
    obtain ⟨z,hz,hz'⟩ := h i hi
    exact ⟨{z},singleton_subset_iff.mpr hz,by simp,by simpa using hz'⟩
  obtain ⟨U,hu,hc⟩ := group_targets _ x id he one_pos hs
  refine ⟨U,hu,hc.trans ?_⟩
  let A := univ.filter (fun a => q a = k)
  let Y := A.image (x ∘ y)
  have hy : (levelNames x y q k).card ≤ 2*A.card + 1 := by
    apply le_trans (card_insert_le _ _)
    have h₁ := card_union_le Y (-Y)
    rw [card_neg] at h₁
    have h₂ : Y.card ≤ A.card := card_image_le
    change (Y ∪ -Y).card + 1 ≤ _
    omega
  have hy' : ((levelNames x y q k).card:ℝ) ≤ 2*A.card+1 := by exact_mod_cast hy
  have ha : (A.card:ℝ) ≤ 49*D*((2:ℝ)^k)^3 := fam.level_count k
  have hp := one_le_mul_of_one_le_of_one_le hd
    (one_le_pow₀ (n := 3) (one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)))
  linarith only [hy',ha,hp]

variable [Fintype L]

/-- A single sample suffices for both classes. The color classes use
signed representatives at their own levels. The complementary class
uses the cutoff level. All blocks have actual inputs as representatives. -/
theorem grouped_outputs (hd : 0 < d) (hm : 0 < I.card) (hD : 1 ≤ D)
    (hM : Fintype.card L ≤ 3*I.card)
    (hg : ∀ a ∈ I \ R, a ∈ B (g a)) (hb : ∀ a, (B a).card ≤ K)
    (hk : K*d^3 ≤ I.card) (ht : ∀ i ∈ T, i ∈ R ∧ Both I (I \ R) table (((2^lo:ℕ):ℝ)*D) i)
    (hn : ¬∃ i J S, Pool I R table B (d^2) i J S)
    (htab : TableBounds I x table E) (he : -E = E)
    (fam : Family x (Ico lo hi) F I.card D q B y)
    (hz : ∀ k, 0 ∈ F k) (hs : ∀ k, -F k = F k) :
    ∃ (S : Finset P) (color : L → ℕ) (U : ℕ → Finset (Finset L)) (V : Finset (Finset L)),
      (S.card:ℝ) ≤ markBudget T.card (Fintype.card P) d ∧
      (∀ k ∈ Ico lo hi,
        Blocks x (allowance E (S.image (x ∘ y)) (higher (Ico lo hi) F k))
          (colorClass T color k) ((colorClass T color k).card+1) (U k) ∧
          ((U k).card:ℝ) ≤ 100*D*((2:ℝ)^k)^3) ∧
      (let A := T.filter (fun i => color i ∉ Ico lo hi)
       Blocks x (allowance E (S.image (x ∘ y)) (higher (Ico lo hi) F lo)) A (A.card+1) V ∧
         (V.card:ℝ) ≤ 90*(2:ℝ)^lo*D+1) := by
  classical
  obtain ⟨S,hS,hh⟩ := common_sample hd hm hg hb hk ht hn q
  let H := fun k => allowance E (S.image (x ∘ y)) (higher (Ico lo hi) F k)
  have hsym : ∀ k, -H k = H k := fun _ => allowance_neg he (symm_higher _ _ _ hs)
  let P' := fun i k => ∃ z ∈ levelNames x y q k, x i - z ∈ H k
  obtain ⟨color,hc,hr⟩ := assign P' lo hi
  have hper : ∀ k ∈ Ico lo hi, ∃ U, Blocks x (H k) (colorClass T color k)
      ((colorClass T color k).card+1) U ∧ (U.card:ℝ) ≤ 100*D*((2:ℝ)^k)^3 := by
    intro k hk
    refine fam.group_names hD k ?_ (hsym k)
    intro i hi
    rw [← (mem_filter.mp hi).2] at hk ⊢
    exact hc i hk
  choose! U hU using hper
  let A := T.filter (fun i => color i ∉ Ico lo hi)
  let W : ℝ := ((2^lo:ℕ):ℝ)
  have hw : 0 < W := by unfold W; positivity
  have hm' : 0 < (I.card:ℝ) := by exact_mod_cast hm
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hA : ∀ i ∈ A, ∃ N ⊆ univ, I.card/(30*(W*D)) ≤ (N.card:ℝ) ∧
      ∀ a ∈ N, x i - x a ∈ H lo := by
    intro i hi
    obtain ⟨hi,hno⟩ := mem_filter.mp hi
    obtain ⟨J,hj,hh⟩ := hh i hi
    rcases hh with ha|ha
    · obtain ⟨k,hk,he⟩ := ha.offset hj htab hg fam hz hs
      exact (hr i hno k hk he).elim
    · obtain ⟨N,hc,ho⟩ := ha.offset hj (by positivity) htab hg fam hz hs
        (fun k hk => (mem_Ico.mp hk).1)
      exact ⟨N,subset_univ _,hc,ho⟩
  obtain ⟨V,hv,hle⟩ := group_targets univ x x hA (by positivity) (hsym lo)
  refine ⟨S,color,U,V,hS,hU,hv,hle.trans ?_⟩
  rw [card_univ]
  apply add_le_add _ le_rfl
  refine (div_le_div_of_nonneg_right (show (Fintype.card L:ℝ) ≤ 3*I.card by exact_mod_cast hM)
    (by positivity : 0 ≤ I.card/(30*(W*D)))).trans_eq ?_
  unfold W
  push_cast
  field_simp
  ring

end Green27.Grouping
