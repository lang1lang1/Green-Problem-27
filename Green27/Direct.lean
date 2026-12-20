import Green27.Mixed

/-! Counting rows of the remaining two types in Section 5.5.
The first positive position ranges over groups. Taking singleton groups
with the uniform law gives the case of two ungrouped outputs.
-/

open Finset Real
open scoped Pointwise

namespace Green27.Walk

noncomputable section

variable {L P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

lemma flat_pair (J : Finset L) [Nonempty J] (Y : L → P) (V : L → Q)
    (p : Law P) (q : Law Q) (a : P) (b : Q) :
    (Law.flat J).mean (fun j => p.hit (Y j.val) a * q.hit (V j.val) b) =
      ((J.filter (fun j => Y j = a ∧ V j = b)).card : ℝ) *
        ((J.card : ℝ)⁻¹ * ((p.p a)⁻¹ * (q.p b)⁻¹)) := by
  have he : (Law.flat J).mean (fun j => p.hit (Y j.val) a * q.hit (V j.val) b) =
      (Law.flat J).mean (fun j => (p.prod q).hit (Y j.val,V j.val) (a,b)) := by
    apply Law.eq
    intro j
    by_cases hy : Y j.val = a <;> by_cases hv : V j.val = b <;>
      simp [Law.prod, Law.hit, hy, hv, mul_comm]
  rw [he, flat_mean J (fun j => (Y j,V j))]
  simp [Law.prod, mul_comm]

variable {G : Type*} [AddCommGroup G] [DecidableEq L] {I : Finset L}
  {x : L → G} {table : Table L} {E O : Finset G} {i : L} {J R : Finset L}
  {U : L → L} {V : L → R} {Y : L → P} {p : Law P} {B : P → Finset L}
  {m k r W : ℕ} {H D : ℝ}

/-- The three bounds needed for direct counting. The inverse reference
mass occurs once in a marginal and once in the pair estimate. -/
structure Loads (p : Law P) (B : P → Finset L) (J R : Finset L)
    (Y : L → P) (V : L → R) (m k : ℕ) (H : ℝ) : Prop where
  small : R.card ≤ 3*k^2
  first : ∀ a, ((J.filter fun j => Y j = a).card : ℝ) * (p.p a)⁻¹ ≤ 3*H*k*m
  second : ∀ b, ((J.filter fun j => V j = b).card : ℝ) * R.card ≤ 3*H*k*m
  groups : ∀ a, ((B a).card : ℝ) * (p.p a)⁻¹ ≤ 3*H*m

omit [Fintype P] in
private lemma joint_le (o : Oriented I table i J U (fun j => (V j).val))
    (h : TableBounds I x table E) (hg : ∀ j ∈ J, U j ∈ B (Y j))
    (a : P) (b : R) :
    (J.filter (fun j => Y j = a ∧ V j = b)).card ≤ 4 * (B a).card := by
  apply o.fiber h _ b.val (filter_subset _ _)
  · intro j hj
    rw [← (mem_filter.mp hj).2.1]
    exact hg j (mem_filter.mp hj).1
  · exact fun j hj => congrArg Subtype.val (mem_filter.mp hj).2.2

omit [DecidableEq L] in
private lemma mean_le {J : Finset L} [Nonempty J] {a b c : ℝ}
    (h : a*b ≤ c*J.card) : a * ((J.card : ℝ)⁻¹ * b) ≤ c := by
  rw [← mul_assoc, mul_right_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (by
    rw [← Fintype.card_coe]; exact Fintype.card_pos))).mpr h

variable [Fintype L] [DecidableEq G]

/-- Convert the frequency counts and group size bound into both marginal
estimates and the joint estimate required by Lemma 3.1. -/
lemma direct_rows [Nonempty L] [Nonempty R] (h : TableBounds I x table E)
    (o : Oriented I table i J U (fun j => (V j).val))
    (y : P → G) (hg : ∀ j ∈ J, U j ∈ B (Y j))
    (ho : ∀ a, ∀ u ∈ B a, x u - y a ∈ O) (hm : 0 < m) (hk : 1 ≤ k)
    (hH : 1 ≤ H) (hM : Fintype.card L ≤ 3*m) (hJ : m ≤ 20*J.card)
    (loads : Loads p B J R Y V m k H) :
    Nonempty (Rows J (Law.flat L) p (Law.flat R) x y (fun b : R => x b.val) k (720*H)
      (E+O) (x i)) := by
  have hj : 0 < J.card := by omega
  let _ : Nonempty J := (card_pos.mp hj).to_subtype
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hm' : (m : ℝ) ≤ 20 * J.card := by exact_mod_cast hJ
  have h₁ : 3*H*k*m ≤ 720 * H * k * J.card := by
    apply le_trans (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 3*H*k))
    nlinarith [show 0 ≤ H * k * J.card by positivity]
  refine ⟨Law.flat J, (fun j => j.val), (fun j => Y j.val), (fun j => V j.val), ?_, ?_,
    ?_, ?_, ?_⟩
  · intro j
    convert add_mem_add (o.error h j.property) (ho _ _ (hg _ j.property)) using 1
    abel
  · intro a
    rw [flat_mean J (fun j => j)]
    simp only [Law.flat, inv_inv]
    apply mean_le
    have hh : (J.filter (fun j => j = a)).card * Fintype.card L ≤ 3*m :=
      (Nat.mul_le_mul (partner_card_one J a) hM).trans (by simp)
    apply le_trans (b := 3 * (m : ℝ)) (by exact_mod_cast hh)
    apply le_trans _ h₁
    have hhk := one_le_mul_of_one_le_of_one_le hH hk'
    nlinarith [mul_le_mul_of_nonneg_right hhk (Nat.cast_nonneg (α := ℝ) m)]
  · intro a
    rw [flat_mean J Y]
    exact mean_le ((loads.first a).trans h₁)
  · intro b
    rw [flat_mean J V]
    simp only [Law.flat, inv_inv, Fintype.card_coe]
    exact mean_le ((loads.second b).trans h₁)
  · intro a b
    rw [flat_pair J Y V]
    simp only [Law.flat, inv_inv, Fintype.card_coe]
    apply mean_le
    have hp : 0 < (p.p a)⁻¹ := inv_pos.mpr (p.positive _)
    have ha : ((J.filter (fun j => Y j = a ∧ V j = b)).card : ℝ) ≤ 4 * (B a).card := by
      exact_mod_cast joint_le o h hg a b
    have hb : (R.card : ℝ) ≤ 3 * (k : ℝ)^2 := by exact_mod_cast loads.small
    calc
      _ ≤ 4 * (B a).card * ((p.p a)⁻¹ * R.card) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * (((B a).card : ℝ) * (p.p a)⁻¹) * R.card := by ring
      _ ≤ 4 * (3*H*m) * (3*(k : ℝ)^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (loads.groups a) (by norm_num)) hb
          (by positivity) (by positivity)
      _ ≤ 4 * (3*H*(20*J.card)) * (3*(k : ℝ)^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = _ := by ring

variable [Nonempty P]

def totalWeight (q : P → ℕ) : ℝ := ∑ a, ((q a : ℝ)^3)⁻¹

omit [DecidableEq P] in
private lemma totalWeight_pos (q : P → ℕ) (hq : ∀ a, 0 < q a) : 0 < totalWeight q :=
  sum_pos (fun a _ => inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (hq a)) _)) univ_nonempty

def weightedLaw (q : P → ℕ) (hq : ∀ a, 0 < q a) : Law P where
  p a := ((q a : ℝ)^3)⁻¹ * (totalWeight q)⁻¹
  positive a := mul_pos (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (hq a)) _))
    (inv_pos.mpr (totalWeight_pos q hq))
  total := by
    rw [← sum_mul]
    exact mul_inv_cancel₀ (totalWeight_pos q hq).ne'

omit [Fintype L] [DecidableEq L] in
private lemma count_small {n : ℕ} (hD : 0 < D) (hR : R.card ≤ 3*r)
    (hsmall : W*(r : ℝ)*D ≤ k*(m : ℝ))
    (hn : (n : ℝ) ≤ W*D) :
    n * (R.card : ℝ) ≤ 3 * (1:ℝ) * k * m := by
  have hR' : (R.card : ℝ) ≤ 3*r := by exact_mod_cast hR
  calc
    _ ≤ W*D * (3*(r : ℝ)) := mul_le_mul hn hR' (by positivity) (by positivity)
    _ = 3*(W*(r : ℝ)*D) := by ring
    _ ≤ _ := by linarith

omit [Fintype L] in
lemma grouped_loads (q : P → ℕ) (hq : ∀ a, 0 < q a)
    (hD : 0 < D) (hH : 1 ≤ H) (hS : totalWeight q ≤ H * D)
    (hR : R.card ≤ 3*r) (hr : r ≤ k^2)
    (hsmall : W*(r : ℝ)*D ≤ k*(m : ℝ))
    (hB : ∀ a, ((B a).card : ℝ) * (q a : ℝ)^3 * D ≤ 2*m)
    (hY : ∀ a, (J.filter (fun j => Y j = a)).card * (q a)^3 ≤ W*r)
    (hV : ∀ b, ((J.filter (fun j => V j = b)).card : ℝ) ≤ W*D) :
    Loads (weightedLaw q hq) B J R Y V m k H := by
  have inv_mass : ∀ a, ((weightedLaw q hq).p a)⁻¹ = (q a : ℝ)^3 * totalWeight q := by
    intro a
    simp [weightedLaw, mul_comm]
  have mulH : 0 < H := by linarith
  refine ⟨hR.trans (Nat.mul_le_mul_left _ hr), ?_, ?_, ?_⟩
  · intro a
    have hy : ((J.filter (fun j => Y j = a)).card : ℝ) * (q a : ℝ)^3 ≤ W * (r : ℝ) := by
      exact_mod_cast hY a
    rw [inv_mass, ← mul_assoc]
    calc
      _ ≤ W * (r : ℝ) * (H * D) := mul_le_mul hy hS (totalWeight_pos q hq).le (by positivity)
      _ = H * (W * (r : ℝ) * D) := by ring
      _ ≤ H * (k * (m : ℝ)) := mul_le_mul_of_nonneg_left hsmall mulH.le
      _ ≤ _ := by nlinarith [show 0 ≤ H*k*m by positivity]
  · intro b
    exact (count_small hD hR hsmall (hV b)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) (by positivity))
  · intro a
    rw [inv_mass, ← mul_assoc]
    calc
      _ ≤ ((B a).card : ℝ) * (q a : ℝ)^3 * (H * D) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      _ = H * (((B a).card : ℝ) * (q a : ℝ)^3 * D) := by ring
      _ ≤ H * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left (hB a) mulH.le
      _ ≤ _ := by nlinarith [show 0 ≤ H*m by positivity]

omit [Fintype L] in
lemma ungrouped_loads [Nonempty R] {Y : L → R} (hD : 0 < D)
    (hR : R.card ≤ 3*r) (hr : r ≤ k^2) (hm : r ≤ m)
    (hsmall : W*(r : ℝ)*D ≤ k*(m : ℝ))
    (hY : ∀ a, ((J.filter (fun j => Y j = a)).card : ℝ) ≤ W*D)
    (hV : ∀ b, ((J.filter (fun j => V j = b)).card : ℝ) ≤ W*D) :
    Loads (Law.flat R) (fun a : R => {a.val}) J R Y V m k 1 := by
  refine ⟨hR.trans (Nat.mul_le_mul_left _ hr), ?_, ?_, ?_⟩
  · intro a
    simp only [Law.flat, inv_inv, Fintype.card_coe]
    exact count_small hD hR hsmall (hY a)
  · exact fun b => count_small hD hR hsmall (hV b)
  · intro a
    simp only [Law.flat, inv_inv, Fintype.card_coe, card_singleton, Nat.cast_one, one_mul, mul_one]
    exact_mod_cast hR.trans (Nat.mul_le_mul_left 3 hm)

omit [Fintype L] [DecidableEq L] in
lemma middle_sizes {K t : ℕ} (hK : 0 < K) (ht : 0 < t) (hw : 2 ≤ W)
    (hm : m ≤ K^2) (hmid : r*W^2*K^2 ≤ m*t^2) :
    let n := ⌈(t : ℝ)/W⌉₊
    r ≤ n^2 ∧ W*(r : ℝ)*((K : ℝ)^2/t) ≤ n*(m : ℝ) := by
  intro n
  have hn : t ≤ W*n := list_length_ge hw
  constructor
  · have he : r * W^2 ≤ t^2 := by
      apply le_of_mul_le_mul_right _ (pow_pos hK 2)
      exact hmid.trans ((Nat.mul_le_mul_right _ hm).trans (mul_comm _ _).le)
    apply le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < W) 2)
    exact he.trans ((Nat.pow_le_pow_left (hn.trans (mul_comm _ _).le) 2).trans (mul_pow n W 2).le)
  · have hb : W*r*K^2 ≤ n*m*t := by
      apply le_of_mul_le_mul_right _ (by omega : 0 < W)
      calc
        _ = r*W^2*K^2 := by ring
        _ ≤ m*t^2 := hmid
        _ = t*(m*t) := by ring
        _ ≤ W*n*(m*t) := Nat.mul_le_mul_right _ hn
        _ = _ := by ring
    rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast ht : 0 < (t : ℝ))]
    exact_mod_cast hb

lemma group_size {n q : ℕ} (hD : 0 < D) (hq : 0 < q)
    (hs : n ≤ ⌈(m : ℝ)/(D*q^3)⌉₊) (hbig : D*(q : ℝ)^3 ≤ m) :
    (n : ℝ) * (q : ℝ)^3 * D ≤ 2*m := by
  have hp : 0 < D*(q : ℝ)^3 := by positivity
  have he := (Nat.cast_le.mpr hs).trans
    (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) hp.le)).le
  rw [mul_assoc, mul_comm _ D, ← le_div_iff₀ hp, mul_div_assoc]
  exact he.trans (by linarith [(one_le_div hp).mpr hbig])

omit [Nonempty P] in
/-- Equation (16) for either choice of the first output alphabet.
Use grouped_loads for the mixed case and ungrouped_loads for singleton groups. -/
theorem direct_cover [Nonempty L] [Nonempty R] (A D' O : Finset G)
    (t W N c : ℕ) (h : TableBounds I x table E)
    (hw : 2 ≤ W) (ht : W ≤ t) (hN : N ≤ c * W^c * t)
    (hA : 0 ∈ A) (hx : ∀ j, x j ∈ A) (hF : 0 ∈ E+O) (hsym : ∀ f ∈ E+O, -f ∈ E+O)
    (y : P → G) (hy : ∀ a, y a ∈ A) (ho : ∀ a, ∀ u ∈ B a, x u - y a ∈ O)
    (hm : 0 < m) (hH : 1 ≤ H) (hM : Fintype.card L ≤ 3*m)
    (rows : ∀ d ∈ D', ∃ (i : L) (J : Finset L) (U : L → L) (Y : L → P) (V : L → R),
      d = x i ∧ Oriented I table i J U (fun j => (V j).val) ∧ (∀ j ∈ J, U j ∈ B (Y j)) ∧
      m ≤ 20*J.card ∧ Loads p B J R Y V m ⌈(t : ℝ)/W⌉₊ H)
    (scale : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      log (k • A).card ≤ log (t • A).card * √((k : ℝ)/t)) :
    ∃ (Z : Finset G) (l : ℕ),
      N • signed D' ⊆ Z + l • (E+O) ∧
      log Z.card ≤ 4 * (3 * (budget c (720*H) : ℝ) + 1)^2 *
        log (t • A).card * (1 + log W)^2 / √(W : ℝ) ∧
      l ≤ W^(6 * budget c (720*H) + 2*c) * t := by
  classical
  let k := ⌈(t : ℝ)/W⌉₊
  have hk : 1 ≤ k := Nat.ceil_pos.mpr (div_pos
    (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast (show 0 < W by omega)))
  let Row (J : Finset L) (d : G) :=
    Nonempty (Rows J (Law.flat L) p (Law.flat R) x y (fun b : R => x b.val) k (720*H) (E+O) d)
  have each : ∀ d ∈ D', d ∈ A ∧ ∃ J : Finset L, Row J d := by
    intro d hd
    obtain ⟨i,J,U,Y,V,rfl,o,hg,hJ,hloads⟩ := rows d hd
    exact ⟨hx i,J,direct_rows h o y hg ho hm hk hH hM hJ hloads⟩
  have sub : signed D' ⊆ A - A := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · simpa using sub_mem_sub hA hA
    rcases mem_union.mp hd with he | he
    · simpa using sub_mem_sub (each d he).1 hA
    · obtain ⟨b,hb,rfl⟩ := mem_neg.mp he
      simpa using sub_mem_sub hA (each b hb).1
  have hex : ∀ d : G, ∃ J : Finset L, d ∈ signed D' → d ≠ 0 → Row J d ∨ Row J (-d) := by
    intro d
    by_cases hd : d ∈ signed D' ∧ d ≠ 0
    · rcases mem_union.mp ((mem_insert.mp hd.1).resolve_left hd.2) with he | he
      · obtain ⟨J,hJ⟩ := (each d he).2
        exact ⟨J,fun _ _ => Or.inl hJ⟩
      · obtain ⟨b,hb,rfl⟩ := mem_neg.mp he
        obtain ⟨J,hJ⟩ := (each b hb).2
        exact ⟨J,fun _ _ => Or.inr (by rw [neg_neg]; exact hJ)⟩
    · exact ⟨∅,fun he hn => (hd ⟨he,hn⟩).elim⟩
  choose J hJ using hex
  exact plant_bound (ω := fun d => ↥(J d)) (p := Law.flat L) (q := p) (r := Law.flat R)
    A _ (E+O) t W N c (720*H) hw ht (by linarith) hN hA sub hx hy
    (fun b : R => hx b.val) hF hsym hJ scale

end

end Green27.Walk

