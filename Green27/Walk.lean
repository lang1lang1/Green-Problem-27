import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
The stationary walk in Section 3. Directed edge mass is the joint law of the
current and next states, with the two orientations kept separate. This lets
us average the number of forward steps without introducing path measures.
-/

open Finset
open scoped Pointwise

namespace Green27.Walk

noncomputable section

variable {Ω : Type*} [Fintype Ω] {G : Type*} [AddCommGroup G]

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  positive : ∀ x, 0 < p x
  total : ∑ x, p x = 1

def density (π : Law Ω) (μ : Ω → Ω → ℝ) (x : Ω) : ℝ := (∑ y, μ x y) / π.p x

def moment (π : Law Ω) (μ : Ω → Ω → ℝ) : ℝ :=
  ∑ x, π.p x * density π μ x ^ 2

/-- The error of a move is determined by its endpoints. -/
structure Insertion (π : Law Ω) (S : Ω → G) (F : Set G) (δ : G) (M : ℝ) where
  μ : Ω → Ω → ℝ
  nonneg : ∀ x y, 0 ≤ μ x y
  total : ∑ x, ∑ y, μ x y = 1
  support : ∀ x y, 0 < μ x y → δ - (S y - S x) ∈ F
  bound : moment π μ + moment π (flip μ) ≤ M

/-- The reverse move has exactly the mass of the corresponding forward move. -/
structure Flow (π : Law Ω) (S : Ω → G) (F : Set G) (δ : G) (ρ : ℝ) where
  b : Ω → Ω → ℝ
  nonneg : ∀ x y, 0 ≤ b x y
  support : ∀ x y, 0 < b x y → δ - (S y - S x) ∈ F
  cap : ∀ x, (∑ y, b x y) + (∑ y, b y x) ≤ π.p x
  mass : ρ ≤ ∑ x, ∑ y, b x y

variable {π : Law Ω} {S : Ω → G} {F : Set G} {δ : G} {ρ M : ℝ}

private lemma density_nonneg (π : Law Ω) {μ : Ω → Ω → ℝ}
    (hμ : ∀ x y, 0 ≤ μ x y) (x : Ω) : 0 ≤ density π μ x :=
  div_nonneg (sum_nonneg fun y _ => hμ x y) (π.positive x).le

private lemma marginal (π : Law Ω) (μ : Ω → Ω → ℝ) (x : Ω) :
    ∑ y, μ x y = π.p x * density π μ x := by
  unfold density
  rw [mul_div_cancel₀ _ (π.positive x).ne']

private lemma row_bound (π : Law Ω) {μ : Ω → Ω → ℝ} (hμ : ∀ x y, 0 ≤ μ x y)
    (x : Ω) (v : Ω → ℝ) (hv : ∀ y, 0 ≤ v y) :
    (∑ y, μ x y / (2 * (density π μ x + v y))) ≤ π.p x / 2 := by
  rcases (density_nonneg π hμ x).eq_or_lt with h | h
  · have hz : ∑ y, μ x y = 0 := by rw [marginal π μ, ← h, mul_zero]
    have he : ∀ y, μ x y = 0 := by
      intro y
      exact le_antisymm ((single_le_sum (f := μ x) (fun z _ => hμ x z) (mem_univ y)).trans hz.le)
        (hμ x y)
    simpa [he] using (half_pos (π.positive x)).le
  · calc
      _ ≤ ∑ y, μ x y / (2 * density π μ x) := by
        apply sum_le_sum
        intro y _
        exact div_le_div_of_nonneg_left (hμ x y) (mul_pos zero_lt_two h)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hv y)) zero_le_two)
      _ = _ := by
        simp_rw [div_eq_mul_inv, ← sum_mul]
        rw [marginal π μ]
        field_simp

private lemma tangent {u v : ℝ} (hu : 0 ≤ u) (hp : 0 < u → 0 < v) (M : ℝ) :
    2 * M * u ≤ 2 * M ^ 2 * (u / (2 * v)) + u * v := by
  rcases hu.eq_or_lt with h | h
  · simp [← h]
  · have hpos := hp h
    have hi : 0 ≤ u * (M - v)^2 := mul_nonneg hu (sq_nonneg _)
    field_simp
    nlinarith

private lemma mean_density (π : Law Ω) (μ : Ω → Ω → ℝ) :
    ∑ x, ∑ y, μ x y * density π μ x = moment π μ := by
  apply sum_congr rfl
  intro x _
  rw [← sum_mul, marginal π μ, mul_assoc, sq]

/-- The two marginal second moments control the fraction of forward steps. -/
def Insertion.flow (I : Insertion π S F δ M) (hM : 0 < M) :
    Flow π S F δ (1 / (2 * M)) := by
  let d := density π I.μ
  let e := density π (flip I.μ)
  have hd := density_nonneg π I.nonneg
  have he := density_nonneg π (μ := flip I.μ) (fun x y => I.nonneg y x)
  let b (x y : Ω) := I.μ x y / (2 * (d x + e y))
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · exact fun x y => div_nonneg (I.nonneg x y)
      (mul_nonneg zero_le_two (add_nonneg (hd x) (he y)))
  · intro x y h
    apply I.support x y
    exact lt_of_le_of_ne (I.nonneg x y) (fun hz => by simp [b, ← hz] at h)
  · intro x
    have h₁ := row_bound π I.nonneg x e he
    have h₂ := row_bound π (μ := flip I.μ) (fun u v => I.nonneg v u) x d hd
    have h₃ : ∑ y, b y x ≤ π.p x / 2 := by
      simpa only [b, d, e, flip, add_comm (density π I.μ _)] using h₂
    exact (add_le_add h₁ h₃).trans (add_halves _).le
  · have ht : ∀ x y, 2 * M * I.μ x y ≤ 2 * M ^ 2 * b x y + I.μ x y * (d x + e y) := by
      intro x y
      apply tangent (I.nonneg x y) _ M
      intro h
      have hsum : 0 < ∑ z, I.μ x z :=
        h.trans_le (single_le_sum (f := I.μ x) (fun z _ => I.nonneg x z) (mem_univ y))
      exact add_pos_of_pos_of_nonneg (div_pos hsum (π.positive x)) (he y)
    have ht' := sum_le_sum (s := univ) (fun x _ =>
      sum_le_sum (s := univ) (fun y _ => ht x y))
    have hm : ∑ x, ∑ y, I.μ x y * (d x + e y) ≤ M := by
      simp_rw [mul_add, sum_add_distrib]
      rw [mean_density π I.μ, sum_comm]
      exact (add_le_add (le_refl _) (mean_density π (flip I.μ)).le).trans I.bound
    simp_rw [sum_add_distrib, ← mul_sum] at ht'
    rw [I.total, mul_one] at ht'
    apply (div_le_iff₀ (mul_pos zero_lt_two hM)).mpr
    apply le_of_mul_le_mul_left _ hM
    nlinarith

def Flow.reverse (T : Flow π S F δ ρ) (hneg : ∀ f ∈ F, -f ∈ F) :
    Flow π S F (-δ) ρ := by
  refine ⟨flip T.b, fun x y => T.nonneg y x, ?_, ?_, ?_⟩
  · intro x y h
    convert hneg _ (T.support y x h) using 1
    abel
  · intro x
    rw [add_comm]
    exact T.cap x
  · rw [sum_comm]
    exact T.mass

/-- A direct one-step estimate for the Bellman function of forward moves. -/
private lemma Flow.increment (T : Flow π S F δ ρ) (v w : Ω → ℝ)
    (loop : ∀ x, v x ≤ w x)
    (forward : ∀ x y, 0 < T.b x y → v y + 1 ≤ w x)
    (backward : ∀ x y, 0 < T.b x y → v x ≤ w y) :
    (∑ x, π.p x * v x) + ρ ≤ ∑ x, π.p x * w x := by
  have hf : ∀ x y, T.b x y * (v y - v x) + T.b x y ≤ T.b x y * (w x - v x) := by
    intro x y
    rcases (T.nonneg x y).eq_or_lt with h | h
    · simp [← h]
    · nlinarith [forward x y h]
  have hb : ∀ x y, T.b y x * (v y - v x) ≤ T.b y x * (w x - v x) := by
    intro x y
    rcases (T.nonneg y x).eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (backward y x h) _) h.le
  have h : ∀ x, (∑ y, ((T.b x y * (v y - v x) + T.b x y) + T.b y x * (v y - v x))) ≤
      π.p x * (w x - v x) := by
    intro x
    apply (sum_le_sum (s := univ) (fun y _ => add_le_add (hf x y) (hb x y))).trans
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (T.cap x) (sub_nonneg.mpr (loop x))
  have h' := sum_le_sum (s := univ) (fun x _ => h x)
  have cancel : (∑ x, ∑ y, T.b y x * (v y - v x)) = -(∑ x, ∑ y, T.b x y * (v y - v x)) := by
    rw [sum_comm]
    simp_rw [← sum_neg_distrib, ← mul_neg, neg_sub]
  simp_rw [sum_add_distrib] at h'
  rw [cancel] at h'
  simp_rw [mul_sub (π.p _) _ _, sum_sub_distrib] at h'
  linarith [T.mass]

/-- A trajectory with k forward steps, retaining only the information
needed by the next round. -/
def Path (S : Ω → G) (F : Set G) (ds : List G) (x : Ω) (k : ℕ) : Prop :=
  ∃ (y : Ω) (a b e : List G),
    (∀ z ∈ a, z ∈ ds) ∧ (∀ z ∈ b, z ∈ ds) ∧ (∀ z ∈ e, z ∈ F) ∧
    k + a.length + b.length = ds.length ∧ e.length ≤ ds.length ∧
    ds.sum = S y - S x + a.sum + 2 • b.sum + e.sum

omit [Fintype Ω] in
private lemma Path.stay (S : Ω → G) (F : Set G) (ds : List G) (x : Ω) :
    Path S F ds x 0 := by
  refine ⟨x, ds, [], [], ?_⟩
  simp

omit [Fintype Ω] in
private lemma Path.loop {ds : List G} {x : Ω} {k : ℕ} (h : Path S F ds x k) (δ : G) :
    Path S F (δ :: ds) x k := by
  obtain ⟨y, a, b, e, ha, hb, he, hk, hn, hs⟩ := h
  refine ⟨y, δ :: a, b, e, ?_, ?_, he, ?_, ?_, ?_⟩
  · exact List.cons_subset_cons δ ha
  · exact fun z hz => List.mem_cons_of_mem _ (hb z hz)
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega
  · simp only [List.sum_cons, hs]; abel

omit [Fintype Ω] in
private lemma Path.forward {ds : List G} {x y : Ω} {k : ℕ} (h : Path S F ds y k)
    (hf : δ - (S y - S x) ∈ F) : Path S F (δ :: ds) x (k+1) := by
  obtain ⟨z, a, b, e, ha, hb, he, hk, hn, hs⟩ := h
  refine ⟨z, a, b, (δ - (S y - S x)) :: e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u hu => List.mem_cons_of_mem _ (ha u hu)
  · exact fun u hu => List.mem_cons_of_mem _ (hb u hu)
  · simpa only [List.forall_mem_cons] using And.intro hf he
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega
  · simp only [List.sum_cons, hs]; abel

omit [Fintype Ω] in
private lemma Path.backward {ds : List G} {x y : Ω} {k : ℕ} (h : Path S F ds x k)
    (hf : -(δ - (S y - S x)) ∈ F) : Path S F (δ :: ds) y k := by
  obtain ⟨z, a, b, e, ha, hb, he, hk, hn, hs⟩ := h
  refine ⟨z, a, δ :: b, -(δ - (S y - S x)) :: e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u hu => List.mem_cons_of_mem _ (ha u hu)
  · exact List.cons_subset_cons δ hb
  · simpa only [List.forall_mem_cons] using And.intro hf he
  · simp only [List.length_cons]; omega
  · simp only [List.length_cons]; omega
  · simp only [List.sum_cons, hs, two_nsmul]; abel

private def best (S : Ω → G) (F : Set G) (ds : List G) (x : Ω) : ℕ := by
  classical
  exact Nat.findGreatest (Path S F ds x) ds.length

omit [Fintype Ω] in
private lemma best_path (S : Ω → G) (F : Set G) (ds : List G) (x : Ω) :
    Path S F ds x (best S F ds x) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le ds.length) (Path.stay S F ds x)

omit [Fintype Ω] in
private lemma Path.le_best {ds : List G} {x : Ω} {k : ℕ} (h : Path S F ds x k) :
    k ≤ best S F ds x := by
  classical
  have hk : k ≤ ds.length := by
    obtain ⟨_, _, _, _, _, _, _, hcount, _⟩ := h
    omega
  exact Nat.le_findGreatest hk h

private lemma best_average (π : Law Ω) (S : Ω → G) (F : Set G) (ρ : ℝ)
    (hneg : ∀ f ∈ F, -f ∈ F) (ds : List G)
    (hds : ∀ δ ∈ ds, Nonempty (Flow π S F δ ρ)) :
    ρ * ds.length ≤ ∑ x, π.p x * best S F ds x := by
  induction ds with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, mul_zero]
    exact sum_nonneg fun x _ => mul_nonneg (π.positive x).le (Nat.cast_nonneg _)
  | cons δ ds ih =>
    obtain ⟨T⟩ := hds δ (by simp)
    specialize ih fun z hz => hds z (List.mem_cons_of_mem _ hz)
    rw [List.length_cons, Nat.cast_succ, mul_add, mul_one]
    apply (add_le_add_left ih ρ).trans
    apply T.increment
    · intro x
      exact_mod_cast ((best_path S F ds x).loop δ).le_best
    · intro x y h
      exact_mod_cast ((best_path S F ds y).forward (T.support x y h)).le_best
    · intro x y h
      exact_mod_cast ((best_path S F ds x).backward (hneg _ (T.support x y h))).le_best

/-- A deterministic trajectory saving at least a fraction ρ of all the terms. -/
theorem telescope (π : Law Ω) (S : Ω → G) (F : Set G) (ρ : ℝ)
    (hneg : ∀ f ∈ F, -f ∈ F) (ds : List G)
    (hds : ∀ δ ∈ ds, Nonempty (Flow π S F δ ρ)) :
    ∃ (x y : Ω) (a b e : List G),
      (∀ z ∈ a, z ∈ ds) ∧ (∀ z ∈ b, z ∈ ds) ∧ (∀ z ∈ e, z ∈ F) ∧
      (a.length : ℝ) + b.length ≤ (1 - ρ) * ds.length ∧ e.length ≤ ds.length ∧
      ds.sum = S y - S x + a.sum + 2 • b.sum + e.sum := by
  have hn : (univ : Finset Ω).Nonempty := by
    by_contra h
    have := π.total
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at this
    exact zero_ne_one this
  obtain ⟨x, _, hx⟩ := exists_max_image univ (best S F ds) hn
  have hs : ρ * ds.length ≤ (best S F ds x : ℝ) := calc
    _ ≤ _ := best_average π S F ρ hneg ds hds
    _ ≤ ∑ y, π.p y * (best S F ds x : ℝ) := by
      exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (hx y hy)) (π.positive y).le
    _ = _ := by rw [← sum_mul, π.total, one_mul]
  obtain ⟨y, a, b, e, ha, hb, he, hk, hn, hsum⟩ := best_path S F ds x
  refine ⟨x, y, a, b, e, ha, hb, he, ?_, hn, hsum⟩
  have h : (best S F ds x : ℝ) + a.length + b.length = ds.length := by exact_mod_cast hk
  linarith

end

end Green27.Walk

