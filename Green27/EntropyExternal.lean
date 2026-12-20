import Green27.EntropySigned
import Green27.Summation

/-! A finite form of the dispersed-output estimate at the maximizing length. -/

open Finset Real
open scoped Classical Pointwise
noncomputable section
universe u v
namespace Green27.Entropy

variable {G : Type u} [AddCommGroup G] [DecidableEq G]
  {A B R X : Finset G} {n k t r u₀ s q : ℕ} {𝓑 : Finset (Finset G)}

/-- A uniform law on the possible supports, with sampled support W,
a shuffled list Y, partner sum Z and aggregate error U. -/
structure Observation (𝓑 : Finset (Finset G)) (q : ℕ) (I J D : ℝ) where
  Ω : Type v
  [finite : Fintype Ω]
  α : Type v
  [eq : DecidableEq α]
  law : Walk.Law Ω
  X : Ω → Finset G
  W : Ω → Finset G
  Y : Ω → α
  Z : Ω → G
  U : Ω → G
  readOut : α → G
  support : ∀ ω, X ω ∈ 𝓑
  uniform : ∀ ω, mass law X (X ω) = ((𝓑.card:ℝ))⁻¹
  sample : ∀ ω, W ω ⊆ X ω ∧ (W ω).card = q
  identity : ∀ ω, (∑ x ∈ X ω, x) = readOut (Y ω) - Z ω + U ω
  information : condInfo law X Y W ≤ I
  partners : H law Z ≤ J
  errors : log (outcomes U).card ≤ D

theorem Layer.observed {I J D : ℝ} (h : Layer B u₀ s 𝓑)
    (o : Observation.{u,v} 𝓑 q I J D) :
    log 𝓑.card ≤ E B q + I + J + D := by
  let := o.finite
  let := o.eq
  have hX : H o.law o.X = log 𝓑.card := by
    unfold H
    simp_rw [o.uniform, ← sum_mul, o.law.total, one_mul, log_inv, neg_neg]
  have dec : ∀ i j, o.Y i = o.Y j → o.Z i = o.Z j → o.U i = o.U j → o.X i = o.X j := by
    intro i j hy hz hu
    have hi := (h.members _ (o.support i)).2
    have hj := (h.members _ (o.support j)).2
    exact h.unique _ (o.support i) _ (o.support j) _ Subset.rfl _ Subset.rfl
      (hi.trans hj.symm) (by rw [o.identity i, o.identity j, hy,hz,hu])
  have hwlog : log (outcomes o.W).card ≤ E B q := by
    exact log_le_log (Nat.cast_pos.mpr (outcome_card_pos o.law o.W))
      (Nat.cast_le.mpr (h.sample_card _ _ o.support o.sample))
  rw [← hX]
  exact (support_entropy o.law o.X o.Y o.W o.Z o.U dec).trans
    (add_le_add (add_le_add (add_le_add hwlog o.information) o.partners) o.errors)

lemma Layer.full (h : Layer B u₀ s 𝓑) : log 𝓑.card ≤ E B s := by
  let T : 𝓑 → Finset G := Subtype.val
  have he : outcomes T = 𝓑 := by
    ext U
    exact ⟨fun hu => by
      obtain ⟨a,-,rfl⟩ := mem_image.mp hu
      exact a.property, fun hu => mem_image.mpr ⟨⟨U,hu⟩,mem_univ _,rfl⟩⟩
  have hcard := h.sample_card T T (fun a => a.property) (k := s)
    (fun a => ⟨Subset.rfl,(h.members _ a.property).2⟩)
  rw [he] at hcard
  exact log_le_log (Nat.cast_pos.mpr (card_pos.mpr h.nonempty)) (Nat.cast_le.mpr hcard)

lemma short_scale (hs : AtScale A k t) (hb : B ⊆ A) (hq : q ≤ t/64) :
    E B q ≤ E A t/8 := by
  have hE : 0 ≤ E A t := log_natCast_nonneg _
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr hs.1
  by_cases hq' : q = 0
  · have hzero : E B q = 0 := by simp [E,hq']
    rw [hzero]
    positivity
  have hle : √((q:ℝ)/t) ≤ 1/8 := by
    rw [Real.sqrt_le_iff]
    have h : (q:ℝ) * 64 ≤ t := by exact_mod_cast (Nat.le_div_iff_mul_le (by decide)).mp hq
    exact ⟨by norm_num,(div_le_iff₀ ht).mpr (by linarith)⟩
  calc
    _ ≤ E A q := log_mono (nsmul_subset_nsmul_left hb)
    _ ≤ E A t * √((q:ℝ)/t) :=
      hs.2.2 q (by omega) ((hq.trans (Nat.div_le_self _ _)).trans hs.2.1)
    _ ≤ E A t * (1/8) := mul_le_mul_of_nonneg_left hle hE
    _ = _ := by ring

lemma SignedLayer.length_cost (h : SignedLayer B n u₀ s 𝓑) (hb : B.Nonempty) :
    E (Walk.signed B) n ≤ 6 * n + 2 * log 𝓑.card := by
  have hu : (u₀:ℝ) ≤ n := Nat.cast_le.mpr h.length
  have hn := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)+1)
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (u₀:ℝ)+1)
  have ht : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hc := h.compare
  unfold E at hc ⊢
  linarith only [hc,h.toLayer.log_card hb,hn,hl,hu,
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) u₀)]

theorem signed_observation [Finite G] (hs : AtScale A k t) (hb : B ⊆ A)
    (hne : B.Nonempty) {I J D : ℝ} (hcost : 0 ≤ I + J + D)
    (ho : ∀ u₀ s 𝓑, SignedLayer B n u₀ s 𝓑 → t/64 < s →
      Nonempty (Observation.{u,v} 𝓑 (t/64) I J D)) :
    E (Walk.signed B) n ≤ E A t/4 + 6*n + 2*(I+J+D) := by
  obtain ⟨u₀,s,𝓑,h⟩ := signed_layer B hne n
  have hl := h.length_cost hne
  rcases le_or_gt s (t/64) with hsmall | hlarge
  · have hcard := h.toLayer.full.trans (short_scale hs hb hsmall)
    linarith only [hl,hcard,hcost]
  · obtain ⟨o⟩ := ho u₀ s 𝓑 h hlarge
    have hcard := h.toLayer.observed o
    have he := short_scale hs hb (le_refl (t/64))
    linarith only [hl,hcard,he]

/-- The external-set bound with the same factor two on the level errors
as in the signed count. For a support of size at most t/64 its sum alone
gives the estimate, so only larger supports require an observation. -/
theorem observed_external [Finite G] (hs : AtScale A k t) (hb : B ⊆ A)
    (hne : B.Nonempty) (hx : X ⊆ Walk.signed B + R)
    (hR : E R (r*t) ≤ t)
    {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hc : 6*r + 2*(C₁+C₂) + 3 ≤ C)
    (S : Finset ℕ) (F : ℕ → Finset G) (extra : ℕ)
    (ho : ∀ u₀ s 𝓑, SignedLayer B (r*t) u₀ s 𝓑 → t/64 < s →
      Nonempty (Observation.{u,v} 𝓑 (t/64) (C₁*t*(1+log ((k:ℝ)/t)))
        (C₂*t*(1+log ((k:ℝ)/t)) + ∑ j ∈ S, E (F j) extra) t)) :
    E X (r*t) ≤ E A t/4 + C*t*(1+log ((k:ℝ)/t)) + 2 * ∑ j ∈ S, E (F j) extra := by
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr hs.1
  have hl := log_nonneg ((one_le_div ht).mpr (Nat.cast_le.mpr hs.2.1))
  have hsum : 0 ≤ ∑ j ∈ S, E (F j) extra := sum_nonneg fun _ _ => log_natCast_nonneg _
  have he := signed_observation hs hb hne (ho := ho) (hcost := by positivity)
  rw [Nat.cast_mul] at he
  have hsub := nsmul_subset_nsmul_left (n := r*t) hx
  rw [nsmul_add] at hsub
  have hx' : E X (r*t) ≤ E (Walk.signed B) (r*t) + E R (r*t) :=
    (log_mono hsub).trans (log_add _ _)
  have hcost := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ (t:ℝ)*(1+log ((k:ℝ)/t)))
  have hex : 0 ≤ (6*(r:ℝ)+3)*t*log ((k:ℝ)/t) := by positivity
  linarith only [hx',he,hR,hcost,hex]

end Green27.Entropy
