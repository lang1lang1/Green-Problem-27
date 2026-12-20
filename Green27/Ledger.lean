import Green27.Summation

/-! The final estimate at the maximizing length. -/

open Finset Real
open scoped Pointwise
noncomputable section
namespace Green27

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The linear combinations in Proposition 6.1 are translated into
inclusions of iterated sumsets. Signed sets are supplied with zero already included. -/
theorem add_representations (A Q R X : Finset G) (s : Finset ℕ) (F B : ℕ → Finset G)
    (r t : ℕ) (n : ℕ → ℕ)
    (ha : A ⊆ Q + R + r • X + ∑ i ∈ s, n i • (F i + B i)) :
    t • A ⊆ t • Q + t • R + (r*t) • X + ∑ i ∈ s, (n i*t) • (F i + B i) := by
  have h := nsmul_subset_nsmul_left (n:=t) ha
  rw [nsmul_add, nsmul_add, nsmul_add, smul_sum] at h
  simp_rw [mul_nsmul]
  exact h

/-- F denotes the original differences, B the mixed differences.
The two extra copies from the common partner set are counted as two
logarithms, even if the underlying sets coincide. -/
theorem ledger (A Q R X : Finset G) (s : Finset ℕ)
    (F B Y Z : ℕ → Finset G) (r t : ℕ) (n L M : ℕ → ℕ)
    (ha : A ⊆ Q + R + r • X + ∑ i ∈ s, n i • (F i + B i))
    (hm : ∀ i ∈ s, (n i*t) • B i ⊆ Z i + L i • (R + higher s F i))
    (hf : ∀ i ∈ s, demand s (fun j => n j*t) L i • F i ⊆ Y i + M i • R) :
    E A t ≤ E Q t + E X (r*t) + E R (t + ((∑ i ∈ s, L i) + ∑ i ∈ s, M i)) +
      (∑ i ∈ s, log (Z i).card) + ∑ i ∈ s, log (Y i).card := by
  let u := (∑ i ∈ s, L i) + ∑ i ∈ s, M i
  have h := (add_representations A Q R X s F B r t n ha).trans
    (add_subset_add (Finset.Subset.refl _)
      (substitute_levels s F B Z Y R (fun i => n i*t) L M hm hf))
  have hh : t • A ⊆ (t • Q + (r*t) • X + (t + u) • R) +
      (∑ i ∈ s, Z i) + ∑ i ∈ s, Y i := by
    rw [add_nsmul]
    exact h.trans (le_of_eq (by unfold u; simp only [add_left_comm, add_comm, add_assoc]))
  have h₁ := (log_mono hh).trans (log_add _ _)
  have h₂ := log_add (t • Q + (r*t) • X + (t + u) • R) (∑ i ∈ s, Z i)
  have h₃ := log_add (t • Q + (r*t) • X) ((t+u) • R)
  have h₄ := log_add (t • Q) ((r*t) • X)
  exact h₁.trans (add_le_add (h₂.trans (add_le_add
    (h₃.trans (add_le_add h₄ le_rfl)) (log_sum s Z))) (log_sum s Y))

/-- Data used by the last counting argument. The coefficient H in the
frequency bounds is independent of the cutoff. The representative and
external-set bounds may depend on the cutoff through C. -/
structure Decomposition (A : Finset G) (k t J : ℕ) (H C : ℝ) where
  levels : Finset ℕ
  Q : Finset G
  R : Finset G
  X : Finset G
  F : ℕ → Finset G
  B : ℕ → Finset G
  Z : ℕ → Finset G
  Y : ℕ → Finset G
  n : ℕ → ℕ
  L : ℕ → ℕ
  M : ℕ → ℕ
  r : ℕ
  extraLength : ℕ
  large : ∀ j ∈ levels, J ≤ j
  reps : (Q.card:ℝ) ≤ C * t * ((k:ℝ)/t)^2
  partition : A ⊆ Q + R + r • X + ∑ i ∈ levels, n i • (F i + B i)
  mixed : ∀ i ∈ levels, (n i*t) • B i ⊆ Z i + L i • (R + higher levels F i)
  primary : ∀ i ∈ levels, demand levels (fun j => n j*t) L i • F i ⊆ Y i + M i • R
  mixed_size : ∀ i ∈ levels, log (Z i).card ≤ H * E A t * psi i
  primary_size : ∀ i ∈ levels, log (Y i).card ≤ H * E A t * psi i
  errors : E R (t + ((∑ i ∈ levels, L i) + ∑ i ∈ levels, M i)) ≤ t
  external : E X (r*t) ≤ E A t / 4 + C * t * (1+log ((k:ℝ)/t)) +
    2 * ∑ i ∈ levels, E (F i) extraLength
  extra : ∀ i ∈ levels, E (F i) extraLength ≤ H * E A t * psi i + E R (M i)
  extra_errors : ∑ i ∈ levels, E R (M i) ≤ (t:ℝ)

def scaleConstant (C : ℝ) := 2 * (6 + log (C+1) + C)

theorem Decomposition.estimate {A : Finset G} {k t J : ℕ} {H C : ℝ}
    (d : Decomposition A k t J H C) (hc : 1 ≤ C)
    (hJ : ∀ s : Finset ℕ, (∀ j ∈ s, J ≤ j) → 4*H * ∑ j ∈ s, psi j ≤ 1/4)
    (ht : 1 ≤ t) (htk : t ≤ k) :
    E A t ≤ scaleConstant C * t * (1 + log ((k:ℝ)/t)) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hh : 1 ≤ (k:ℝ)/t := (one_le_div ht').mpr (by exact_mod_cast htk)
  have hQ := representatives_bound _ ht hc hh d.reps
  have h₀ := ledger A d.Q d.R d.X d.levels d.F d.B d.Y d.Z d.r t d.n d.L d.M
    d.partition d.mixed d.primary
  have hm := Finset.sum_le_sum d.mixed_size
  have hp := Finset.sum_le_sum d.primary_size
  have hX := Finset.sum_le_sum d.extra
  rw [sum_add_distrib] at hX
  have he : 0 ≤ E A t := log_natCast_nonneg _
  have hψ : 4 * (∑ j ∈ d.levels, H * E A t * psi j) ≤ E A t / 4 := by
    rw [← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hJ d.levels d.large) he]
  unfold scaleConstant
  linarith only [hQ,h₀,hm,hp,hX,hψ,d.external,d.errors,d.extra_errors,
    mul_nonneg ht'.le (log_nonneg hh)]

end Green27
