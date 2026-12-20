import Green27.GroupingBands
import Green27.Direct

/-! Grouping by mixed rows (Section 5.4). A single weight threshold z⁻³/160
also handles an output whose original and new levels coincide.
-/

open Finset Real
open scoped Pointwise

namespace Green27.Grouping
open Green27.Walk

variable {L P : Type*}

def layer (a r f : ℕ) := min a (Nat.log 2 (f * (2^a)^3 / r))

lemma layer_freq {a r f j : ℕ} (hr : 0 < r) (hj : 0 < j) (h : layer a r f = j) :
    j ≤ a ∧ r * 2^j ≤ f * (2^a)^3 := by
  have hh : j ≤ Nat.log 2 (f * (2^a)^3 / r) := h ▸ min_le_right _ _
  have hn : f * (2^a)^3 / r ≠ 0 := by
    intro hn
    rw [hn, Nat.log_zero_right] at hh
    omega
  refine ⟨h ▸ min_le_left _ _, ?_⟩
  rw [mul_comm r]
  exact (Nat.le_div_iff_mul_le hr).mp ((Nat.pow_le_pow_right (by decide) hh).trans
    (Nat.pow_log_le_self _ hn))

lemma layer_low {a r f l : ℕ} (hr : 0 < r) (ha : l ≤ a) (h : layer a r f < l) :
    f * (2^a)^3 < 2^l * r := by
  by_contra! hn
  exact h.not_ge (le_min ha
    (Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le hr).mpr hn)))

lemma layer_upper {a r f j : ℕ} (hr : 0 < r) (ha : j < a) (h : layer a r f = j) :
    f * (2^a)^3 < 2 * 2^j * r := by
  apply layer_low hr (show j + 1 ≤ a from ha) (by omega : layer a r f < j+1) |>.trans_le
  rw [pow_succ']

def mixedNbr (s : Finset P) (q : P → ℕ) (r : ℕ) (f : P → ℕ) (j : ℕ) :=
  s.filter fun b => layer (q b) r (f b) = j

noncomputable def weight (q : P → ℕ) (b : P) := 1 / ((2:ℝ)^(q b))^3

def eligible (s : Finset P) (q : P → ℕ) (r : ℕ) (f : P → ℕ) (j : ℕ) : Prop :=
  1 / (160 * ((2:ℝ)^j)^3) ≤ ∑ b ∈ mixedNbr s q r f j, weight q b

variable {s : Finset P} {q : P → ℕ} {r j lo hi : ℕ} {f : P → ℕ}

private lemma small_mass (hr : 0 < r) (hj : 0 < j) (h : ¬eligible s q r f j) :
    ((∑ b ∈ mixedNbr s q r f j, f b : ℕ) : ℝ) ≤ (r:ℝ)/80 * (1 / (2:ℝ)^j) := by
  classical
  have rare : ∀ b ∈ mixedNbr s q r f j, j < q b := by
    intro b hb
    have hle := (layer_freq hr hj (mem_filter.mp hb).2).1
    apply lt_of_le_of_ne hle
    intro he
    apply h
    apply le_trans _ (single_le_sum (f := weight q) (fun b _ => by unfold weight; positivity) hb)
    unfold weight
    rw [he]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have bound : ∀ b ∈ mixedNbr s q r f j, (f b : ℝ) ≤ 2 * (2:ℝ)^j * r * weight q b := by
    intro b hb
    unfold weight
    rw [← mul_div_assoc,mul_one, le_div_iff₀ (by positivity)]
    exact_mod_cast (layer_upper hr (rare b hb) (mem_filter.mp hb).2).le
  rw [Nat.cast_sum]
  apply (sum_le_sum bound).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (lt_of_not_ge h).le
    (by positivity : (0:ℝ) ≤ 2 * (2:ℝ)^j * r)).trans
  have hpow := one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) r)]

lemma low_mass {m : ℕ} (hr : 0 < r) (hm : r ≤ m) (hl : 0 < lo)
    (hlevels : ∀ b ∈ s, q b ∈ Ico lo hi)
    (hf : m ≤ 10 * ∑ b ∈ s, f b) (h : ∀ j ∈ Ico lo hi, ¬eligible s q r f j) :
    m ≤ 20 * ∑ b ∈ s with f b * (2^(q b))^3 < 2^lo * r, f b := by
  let H := s.filter (fun b => ¬f b * (2^(q b))^3 < 2^lo * r)
  have key : ((∑ b ∈ H, f b : ℕ) : ℝ) ≤ (r : ℝ) / 40 := by
    have haux : ∑ b ∈ H, f b ≤ ∑ j ∈ Ico lo hi, ∑ b ∈ mixedNbr s q r f j, f b := by
      simp only [H, mixedNbr, sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro b hb
      by_cases he : f b * (2^(q b))^3 < 2^lo * r
      · simp [he]
      · have hx := mem_Ico.mp (hlevels b hb)
        have hmem : layer (q b) r (f b) ∈ Ico lo hi := mem_Ico.mpr
          ⟨le_of_not_gt (fun h' => he (layer_low hr hx.1 h')),
            lt_of_le_of_lt (min_le_left _ _) hx.2⟩
        simp [he, hmem]
    apply (Nat.cast_le.mpr haux).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun j hj => small_mass hr (hl.trans_le (mem_Ico.mp hj).1) (h j hj))).trans
    rw [← mul_sum]
    have hp : (∑ j ∈ Ico lo hi, 1 / (2:ℝ)^j) ≤ 2 :=
      (inverse_sum lo hi).trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
    apply (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (r:ℝ)/80)).trans
    linarith
  have hh : 40 * (∑ b ∈ H, f b) ≤ r := by
    exact_mod_cast (show (40:ℝ) * ((∑ b ∈ H, f b : ℕ) : ℝ) ≤ r by linarith)
  have hh' := sum_filter_add_sum_filter_not s (fun b => f b * (2^(q b))^3 < 2^lo * r) f
  unfold H at hh
  omega

variable [DecidableEq L] [DecidableEq P] {G : Type*} [AddCommGroup G] [DecidableEq G]

def secondary (I : Finset L) (s : Finset P) (q : P → ℕ) (r : ℕ) (f : L → P → ℕ)
    (x : L → G) (y : P → G) (j : ℕ) : Finset G :=
  signed (I.biUnion fun i => (mixedNbr s q r (f i) j).image fun b => x i - y b)

private lemma mixed_level (I : Finset L) (s : Finset P) (q : P → ℕ)
    (r : ℕ) (f : L → P → ℕ) (x : L → G) (y : P → G) (j : ℕ)
    {D : ℝ} (hD : 1 ≤ D) (hmass : ∑ b ∈ s, weight q b ≤ 49*D)
    (A : Finset L) (hA : A ⊆ I) (h : ∀ i ∈ A, eligible s q r (f i) j) :
    ∃ U, Blocks x (secondary I s q r f x y j) A (I.card+1) U ∧
      (U.card : ℝ) ≤ 7841 * D * ((2:ℝ)^j)^3 := by
  let N := fun i => mixedNbr s q r (f i) j
  let δ := 1 / (160*((2:ℝ)^j)^3)
  have hn : ∀ i ∈ A, N i ⊆ s := fun _ _ => filter_subset _ _
  have he : ∀ i ∈ A, ∀ b ∈ N i, x i - y b ∈ secondary I s q r f x y j ∧
      y b - x i ∈ secondary I s q r f x y j := by
    intro i hi b hb
    let T := I.biUnion fun a => (N a).image fun c => x a - y c
    have ht : x i - y b ∈ T := mem_biUnion.mpr ⟨i,hA hi,mem_image_of_mem _ hb⟩
    exact ⟨mem_insert_of_mem (mem_union_left _ ht),
      mem_insert_of_mem (mem_union_right _ (mem_neg.mpr ⟨_,ht,neg_sub _ _⟩))⟩
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨U,hU,hc⟩ := partition A s N (weight q) δ hδ
    (fun _ _ => by unfold weight; positivity) hn h x y _ he (I.card+1) (Nat.succ_pos _)
  refine ⟨U,hU,hc.trans ?_⟩
  have hc' : (A.card:ℝ) / ↑(I.card+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (card_le_card hA).trans (Nat.le_succ _)
  have hpow := one_le_mul_of_one_le_of_one_le hD
    (one_le_pow₀ (n := 3) (one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)))
  apply (add_le_add (div_le_div_of_nonneg_right hmass hδ.le) hc').trans
  unfold δ
  rw [div_div_eq_mul_div, div_one]
  linarith

/-- High mixed rows are grouped into O(D z³) blocks. For any unassigned
input at least m/20 low rows remain for the direct count of Section 5.5. -/
theorem mixed_groups (I : Finset L) (s : Finset P) (q : P → ℕ)
    (f : L → P → ℕ) (x : L → G) (y : P → G) {D : ℝ} {m : ℕ}
    (hD : 1 ≤ D) (hmass : ∑ b ∈ s, weight q b ≤ 49*D)
    (hr : 0 < r) (hm : r ≤ m) (hl : 0 < lo) (hlevels : ∀ b ∈ s, q b ∈ Ico lo hi)
    (hf : ∀ i ∈ I, m ≤ 10 * ∑ b ∈ s, f i b) :
    ∃ (color : L → ℕ) (U : ℕ → Finset (Finset L)),
      (∀ j ∈ Ico lo hi, Blocks x (secondary I s q r f x y j) (colorClass I color j)
        (I.card+1) (U j) ∧ ((U j).card : ℝ) ≤ 7841 * D * ((2:ℝ)^j)^3) ∧
      ∀ i ∈ I, color i ∉ Ico lo hi →
        m ≤ 20 * ∑ b ∈ s with f i b * (2^(q b))^3 < 2^lo * r, f i b := by
  obtain ⟨g,hg,hn⟩ := assign (fun i => eligible s q r (f i)) lo hi
  have hper : ∀ j : ℕ, ∃ U, j ∈ Ico lo hi →
      Blocks x (secondary I s q r f x y j) (colorClass I g j) (I.card+1) U ∧
        (U.card : ℝ) ≤ 7841 * D * ((2:ℝ)^j)^3 := by
    intro j
    by_cases hj : j ∈ Ico lo hi
    · have hh : ∀ i ∈ colorClass I g j, eligible s q r (f i) j := by
        intro i hi
        rw [← (mem_filter.mp hi).2] at hj ⊢
        exact hg i hj
      obtain ⟨U,hU,hb⟩ := mixed_level I s q r f x y j hD hmass _ (filter_subset _ _) hh
      exact ⟨U,fun _ => ⟨hU,hb⟩⟩
    · exact ⟨∅,fun h => (hj h).elim⟩
  choose U hU using hper
  exact ⟨g,U,hU,fun i hi h => low_mass hr hm hl hlevels (hf i hi) (hn i h)⟩


variable [Fintype L]

omit [DecidableEq P] in
/-- Apply (15) to the entire difference family selected at level j.
The caller supplies the common offset set for all groups of level ≥ j. -/
theorem secondary_cover [Nonempty L] {I : Finset L} {table : Table L} {x : L → G}
    {E : Finset G} (R : Finset L) [Nonempty R] (A O : Finset G)
    (T : Finset L) (s : Finset P) (q : P → ℕ) (B : P → Finset L) (y : P → L)
    (J : L → P → Finset L) (U : L → P → L → L) (V : L → P → L → R)
    (t j N c r : ℕ) (h : TableBounds I x table E)
    (hj : 0 < j) (ht : 2^j ≤ t) (hN : N ≤ c * (2^j)^c * t)
    (hr : 0 < r) (hR : R.card ≤ 3*r)
    (hA : 0 ∈ A) (hx : ∀ a, x a ∈ A) (hF : 0 ∈ E+O) (hsym : ∀ a ∈ E+O, -a ∈ E+O)
    (hB : ∀ b ∈ s, (B b).card * (2^(q b))^3 ≤ 2*t)
    (hM : ∀ b ∈ s, Fintype.card L * (2^(q b))^3 ≤ 3*(t*r))
    (hO : ∀ b ∈ s, j ≤ q b → ∀ u ∈ B b, x u - x (y b) ∈ O)
    (rows : ∀ i ∈ T, ∀ b ∈ s, Oriented I table i (J i b) (U i b) (fun a => (V i b a).val) ∧
      ∀ a ∈ J i b, U i b a ∈ B b)
    (scale : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      log (k • A).card ≤ log (t • A).card * √((k : ℝ)/t)) :
    ∃ (Z : Finset G) (l : ℕ),
      N • secondary T s q r (fun i b => (J i b).card) x (fun b => x (y b)) j ⊆ Z + l • (E+O) ∧
      log Z.card ≤ 4 * (3 * (budget c 24 : ℝ) + 1)^2 *
        log (t • A).card * (1 + log ((2^j : ℕ):ℝ))^2 / √((2^j : ℕ):ℝ) ∧
      l ≤ (2^j)^(6 * budget c 24 + 2*c) * t := by
  have h2 : 2 ≤ 2^j := by simpa using (Nat.pow_le_pow_right (n := 2) (by decide) hj)
  apply mixed_cover R A _ O t _ N c r h h2 ht hN hr hR hA hx hF hsym _ scale
  intro d hd hn
  let S := T.biUnion fun i => (mixedNbr s q r (fun b => (J i b).card) j).image
    (fun b => x i - x (y b))
  have hh : d ∈ S ∨ -d ∈ S := by
    rcases mem_union.mp ((mem_insert.mp hd).resolve_left hn) with he | he
    · exact Or.inl he
    · obtain ⟨z,hz,rfl⟩ := mem_neg.mp he
      exact Or.inr (by rw [neg_neg]; exact hz)
  have hh' : ∃ a ∈ S, d = a ∨ -d = a := hh.elim
    (fun h' => ⟨d,h',Or.inl rfl⟩) (fun h' => ⟨-d,h',Or.inr rfl⟩)
  obtain ⟨a,ha,he⟩ := hh'
  obtain ⟨i,hi,him⟩ := mem_biUnion.mp ha
  obtain ⟨b,hmem,rfl⟩ := mem_image.mp him
  obtain ⟨hb,hl⟩ := mem_filter.mp hmem
  obtain ⟨hle,hf⟩ := layer_freq hr hj hl
  obtain ⟨hor,hu⟩ := rows i hi b hb
  exact ⟨i,y b,2^(q b),B b,J i b,U i b,V i b,he,hor,hu,hO b hb hle,
    Nat.pow_le_pow_right (by decide) hle,hB b hb,hM b hb,hf⟩

end Green27.Grouping

