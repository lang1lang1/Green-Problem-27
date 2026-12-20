import Green27.Main

/-! The order statement along the primes. -/
open Asymptotics Filter Real
namespace Green27
noncomputable section

def primesAtTop : Filter ℕ := atTop ⊓ Filter.principal {p : ℕ | p.Prime}

/-- The real infimum over cardinalities of sets without unique sums. -/
def realMinimum (p : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ NoUniqueSums A ∧ x = A.card}

theorem realMinimum_eq (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    realMinimum p = (m p : ℝ) := by
  obtain ⟨A,hA,hm,h⟩ := prime_spec p hp h3
  unfold realMinimum
  apply IsLeast.csInf_eq
  refine ⟨⟨A,hA.symm ▸ hm,h,by rw [hA]⟩,?_⟩
  rintro _ ⟨B,hB,hb,rfl⟩
  exact Nat.cast_le.mpr (minimum_le hB hb)

/-- Green's Problem 27, in order-of-growth notation. -/
theorem green_27 : realMinimum =Θ[primesAtTop] (fun p : ℕ => (log p)^2) := by
  obtain ⟨c,C,hc,_,h⟩ := prime_order
  constructor
  · refine isBigO_iff.mpr ⟨C,eventually_inf_principal.mpr (eventually_atTop.mpr ⟨3,?_⟩)⟩
    intro p h3 hp
    rw [realMinimum_eq p hp h3, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact (h p hp h3).2
  · refine isBigO_iff.mpr ⟨c⁻¹,eventually_inf_principal.mpr (eventually_atTop.mpr ⟨3,?_⟩)⟩
    intro p h3 hp
    rw [realMinimum_eq p hp h3, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_inv_mul_iff₀ hc).mpr (h p hp h3).1

end
end Green27
