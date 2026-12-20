import Green27.EntropyCandidates

/-! The finite estimate of Lemma 4.1, before taking asymptotics. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy
namespace Shuffle

variable {Ω ι τ β L : Type*} [DecidableEq ι] [Fintype ι] [Fintype β] [DecidableEq β]
  [DecidableEq L] [Fintype L] [DecidableEq τ] [Fintype τ]

def rowLaw (E : τ → β → Prop) (T : τ → β → Bool → L) (i : τ) (u : L) :=
  (((choices E T (i,true) u).card : ℝ) + (choices E T (i,false) u).card) /
    (2 * ((partners E i).card : ℝ))

omit [DecidableEq β] [DecidableEq τ] [Fintype τ] in
private lemma row_total (E : τ → β → Prop) (T : τ → β → Bool → L)
    (i : τ) (hp : 0 < ((partners E i).card : ℝ)) :
    ∑ u, rowLaw E T i u = 1 := by
  have h (b : Bool) : ∑ u, ((choices E T (i,b) u).card : ℝ) = (partners E i).card := by
    have e : ∀ u, ((choices E T (i,b) u).card : ℝ) =
        ∑ j ∈ partners E i, if T i j b = u then (1 : ℝ) else 0 := by
      intro u
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    simp_rw [e]
    rw [sum_comm]
    simp
  unfold rowLaw
  simp_rw [div_eq_mul_inv, ← sum_mul]
  rw [sum_add_distrib, h, h, ← two_mul, mul_inv_cancel₀ (by positivity)]

omit [DecidableEq β] [DecidableEq τ] [Fintype τ] [Fintype L] in
private lemma row_le (E : τ → β → Prop) (T : τ → β → Bool → L) {h Δ : ℝ}
    (hh : 0 < h) (i : τ) (hp : h ≤ ((partners E i).card : ℝ)) (u : L)
    (hm : (((partners E i).filter (fun j => T i j true = u ∨ T i j false = u)).card : ℝ) ≤ Δ) :
    0 ≤ rowLaw E T i u ∧ rowLaw E T i u ≤ Δ/h := by
  have hc (b : Bool) : ((choices E T (i,b) u).card : ℝ) ≤ Δ := by
    apply le_trans _ hm
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj, by cases b <;> tauto⟩
  have hΔ := (Nat.cast_nonneg _).trans (hc true)
  have hpos := hh.trans_le hp
  unfold rowLaw
  refine ⟨by positivity, ?_⟩
  apply (div_le_div_iff₀ (by positivity) hh).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr (hc true)) hh.le,
    mul_nonneg (sub_nonneg.mpr (hc false)) hh.le, mul_nonneg hΔ (sub_nonneg.mpr hp)]

omit [DecidableEq ι] [DecidableEq β] [Fintype L] [Fintype τ] in
private lemma total_choices (E : τ → β → Prop) (T : τ → β → Bool → L) {d a : ℝ}
    (ha : 0 < a) (hd : 0 < d)
    (hb : ∀ i, 0 < ((partners E i).card : ℝ) ∧ ((partners E i).card : ℝ) ≤ d)
    (r : ι → τ) (hr : Function.Injective r) (x : Finset τ) (hx : univ.image r = x) (u : L) :
    ∑ b, ((choices (E ∘ r) (T ∘ r) b u).card : ℝ) ≤
      (4 * Fintype.card ι * d) * mix (rowLaw E T) a x u := by
  have hcnt : (x.card : ℝ) * mean x (fun i => rowLaw E T i u) =
      ∑ i ∈ x, rowLaw E T i u := by
    rcases x.eq_empty_or_nonempty with h | h
    · simp [h]
    unfold mean
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (card_pos.mpr h)).ne'
  have eq : x.card = Fintype.card ι := by
    rw [← hx, card_image_of_injective _ hr, card_univ]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, 2*d * rowLaw E T (r i) u := by
      apply sum_le_sum
      intro i _
      rw [Fintype.sum_bool]
      have hpos := (hb (r i)).1
      have hle := (hb (r i)).2
      change ((choices E T (r i,true) u).card : ℝ) + (choices E T (r i,false) u).card ≤ _
      unfold rowLaw
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two)
        (by positivity))
      rw [mul_div_cancel₀ _ (by positivity)]
    _ = 2*d * (x.card * mean x (fun i => rowLaw E T i u)) := by
      rw [hcnt, ← mul_sum, ← hx, sum_image hr.injOn]
    _ ≤ _ := by
      unfold mix
      rw [eq]
      nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) hd.le)
        ha.le]

variable [Fintype Ω]

/-- The finite information bound. Here h is the lower bound on the number
of partners, and D is a lower bound on the reciprocal atom probabilities
for the joint list of partners and the independent permutation. -/
theorem dispersed_information (P : Walk.Law Ω) (X W : Ω → Finset τ)
    (J : Ω → ι → β) (π : Ω → Equiv.Perm (Slot ι)) (Y : Ω → Slot ι → L)
    (E : τ → β → Prop) (T : τ → β → Bool → L)
    (r : Finset τ → ι → τ) (hr : ∀ x ∈ outcomes X, Function.Injective (r x) ∧ univ.image (r x) = x)
    {d h Δ D : ℝ} (hd : 0 < d) (hh : 0 < h) (hD : 0 < D)
    (hL : 0 < Fintype.card L)
    (hrows : ∀ i, h ≤ ((partners E i).card : ℝ) ∧ ((partners E i).card : ℝ) ≤ d)
    (hpre : ∀ u v, preimages E T u v ≤ 4)
    (hdeg : ∀ i u,
      (((partners E i).filter (fun j => T i j true = u ∨ T i j false = u)).card : ℝ) ≤ Δ)
    {k : ℕ} (hk : 2 ≤ k)
    (hw : UniformGiven P (pair X Y) W (fun z => z.1.powersetCard k))
    (hj : ∀ ω i, E (r (X ω) i) (J ω i))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = T (r (X ω) i) (J ω i) b)
    (hatom : ∀ ω, mass P (pair (pair W X) (pair J π)) ((W ω,X ω),(J ω,π ω)) ≤
      mass P (pair W X) (W ω,X ω) / D)
    (hjoint : ∀ x ∈ outcomes X, ∀ i j, i ≠ j → ∀ u v,
      ∑ ω with X ω = x, (if J ω i = u ∧ J ω j = v then P.p ω else 0) ≤
        mass P X x * (1/h)^2) :
    condInfo P X Y W ≤
      (Fintype.card ι : ℝ) * Real.log (16 * (2 * (Fintype.card L : ℝ))^2 +
        (1/h)^2 * d * (4 * Fintype.card ι * d)^2) - Real.log D +
      2 * (Fintype.card ι : ℝ) * Real.log (1 + (Δ/h) / (k * (Fintype.card L : ℝ)⁻¹)) := by
  let M := (Fintype.card L : ℝ)
  let a := M⁻¹
  have hm : 0 < M := Nat.cast_pos.mpr hL
  have ha : 0 < a := inv_pos.mpr hm
  have pos := fun i => hh.trans_le (hrows i).1
  have hlaw i u := row_le E T hh i (hrows i).1 u (hdeg i u)
  have hmixed (x : Finset τ) (u : L) : a / 2 ≤ mix (rowLaw E T) a x u := by
    unfold mix
    have he : 0 ≤ mean x (fun i => rowLaw E T i u) :=
      div_nonneg (sum_nonneg fun i _ => (hlaw i u).1) (Nat.cast_nonneg _)
    linarith
  have hrho (x : Finset τ) (u : L) := (half_pos ha).trans_le (hmixed x u)
  have hA (x : Finset τ) (u : L) : (mix (rowLaw E T) a x u)⁻¹ ≤ 2*M := by
    apply (inv_anti₀ (half_pos ha) (hmixed x u)).trans
    unfold a
    field_simp
    exact le_rfl
  have hcard : ∀ x ∈ outcomes X, ∀ u v, preimages (E ∘ r x) (T ∘ r x) u v ≤ 4 := by
    intro x hx u v
    apply le_trans _ (hpre u v)
    let f (i : τ) :=
      ((partners E i).filter (fun j => T i j true = u ∧ T i j false = v)).card
    change ∑ i, f (r x i) ≤ ∑ j, f j
    rw [← sum_image (hr x hx).1.injOn]
    exact sum_le_sum_of_subset (subset_univ _)
  have hK := fun x hx => total_choices E T ha hd
    (fun i => ⟨pos i,(hrows i).2⟩) (r x) (hr x hx).1 x (hr x hx).2
  have hweight := mean_candidate_weight P X J π Y (fun x => E ∘ r x)
    (fun x => T ∘ r x) _ hrho hj hy (sq_nonneg _) hA hcard hK
    (fun _ _ _ => (hrows _).2) hjoint
  exact sample_information P X W J π Y (fun x => E ∘ r x) (fun x => T ∘ r x)
    (rowLaw E T) (fun i => row_total E T i (pos i)) ha (mul_inv_cancel₀ hm.ne')
    hlaw hk hw hj hy (by positivity) hD hatom hweight

end Shuffle

end Green27.Entropy
