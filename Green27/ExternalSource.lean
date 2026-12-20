import Green27.Connection
import Green27.EntropyExternal

/-! The two ways of counting the sums of the external labels. -/
open Finset Real
open scoped Pointwise
universe u
noncomputable section
namespace Green27
open Walk Grouping Elimination

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A R : Finset G}
variable {a : Alphabet G} {t J b r e : ℕ} {C : ℝ}

inductive ExternalSource (A R : Finset G) (a : Alphabet G)
    (t J b r e : ℕ) (C : ℝ) : Prop where
  | zero (h : a.X ⊆ {(0:G)})
  | direct (B D X : Finset G) (c : ℕ) (hs : a.X = signed X) (hx : X ⊆ (B ∪ D) + R)
      (hb : DirectBound A B (R + higher a.s a.F J) t J (r*t) c)
      (hd : DirectBound A D (R + higher a.s a.F J) t J (r*t) c)
      (hw : 2*directCost c * psi J ≤ 1/4)
      (hlen : 2*((2^J)^directDegree c*t) + r*t ≤ errorLength a.s b t)
      (he : 8*((2^J)^directDegree c*t) ≤ e)
  | entropy (B : Finset G) (hb : B ⊆ A) (hne : B.Nonempty)
      (hx : a.X ⊆ signed B + R) (hlen : r*t ≤ errorLength a.s b t)
      (C₁ C₂ : ℝ) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hc : 6*r + 2*(C₁+C₂) + 3 ≤ C)
      (ho : ∀ u₀ s 𝓑, Entropy.SignedLayer B (r*t) u₀ s 𝓑 → t/64 < s →
        Nonempty (Entropy.Observation.{u,u} 𝓑 (t/64) (C₁*t*(1+log ((K A.card:ℝ)/t)))
          (C₂*t*(1+log ((K A.card:ℝ)/t)) + ∑ j ∈ a.s, E (a.F j) e) t))

theorem ExternalSource.bound [Finite G] (h : ExternalSource A R a t J b r e C)
    (hc : 1 ≤ C) (hs : AtScale A (K A.card) t) (hj : ∀ j ∈ a.s, J ≤ j)
    (hz : 0 ∈ R) (hr : -R = R)
    (hm : ((a.s.card:ℝ)+1)*E R (errorLength a.s b t) ≤ t) :
    E a.X (r*t) ≤ E A t/4 + C*t*(1+log ((K A.card:ℝ)/t)) +
      2 * ∑ j ∈ a.s, E (a.F j) e := by
  have err (v : ℕ) (hv : v ≤ errorLength a.s b t) : E R v ≤ t := by
    have h0 : 0 ≤ E R (errorLength a.s b t) := log_natCast_nonneg _
    exact (log_mono (nsmul_subset_nsmul (Subset.refl _) hz hv)).trans
      ((le_mul_of_one_le_left h0 (by simp : (1:ℝ) ≤ a.s.card+1)).trans hm)
  cases h with
  | zero h =>
    have hs' : E a.X (r*t) ≤ 0 := by
      simpa [E,nsmul_singleton] using log_mono (nsmul_subset_nsmul_left (n:=r*t) h)
    have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr hs.1
    have hh := log_nonneg ((one_le_div ht).mpr (Nat.cast_le.mpr hs.2.1))
    have hE : 0 ≤ E A t := log_natCast_nonneg _
    have hsum : 0 ≤ ∑ j ∈ a.s, E (a.F j) e := sum_nonneg fun _ _ => log_natCast_nonneg _
    exact hs'.trans (by positivity)
  | direct B D X c hX hx hb hd hw hlen he =>
    rw [hX]
    obtain ⟨v,hv,h⟩ := external_of_direct hx hr hz hb hd hj hw (err _ hlen) hc hs.1 hs.2.1
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum (fun j hj' =>
      log_mono (nsmul_subset_nsmul (Subset.refl _) (a.hf j hj') (hv.trans he)))) (by norm_num)))
  | entropy B hb hne hx hlen C₁ C₂ h₁ h₂ hc' ho =>
    exact Entropy.observed_external hs hb hne hx (err _ hlen) h₁ h₂ hc' _ _ _ ho

end Green27
