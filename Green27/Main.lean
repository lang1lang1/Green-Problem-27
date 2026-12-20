import Green27.Complete
import Green27.GroupingBuild

/-! The order of the minimum in Green's Problem 27. -/

open Real
universe u
namespace Green27

theorem hasTraces : HasTraces.{u} := by
  obtain ⟨J₀,h₀⟩ := cutoff_exists
  refine ⟨finalDegree,J₀,?_⟩
  intro J hj hJ
  obtain ⟨hj',hw⟩ := h₀ J hj
  obtain ⟨N,hN⟩ := scale_threshold.{u} J
  refine ⟨N,totalCost J,allowance_le (le_max_left _ _),?_⟩
  intro Γ _ _ _ _ _ A ha hu hn hp t hs _ hlog d hfirst
  obtain ⟨hcard,herr,hr⟩ := hN A.card hn
  have reg := hr t hs.1 hs.2.1 hlog
  obtain ⟨s⟩ := Grouping.stage reg hJ ha hs d hfirst
  exact complete_stage s reg hj' hw hcard hu hp herr

/-- Theorem 1.1 for finite abelian groups of odd order. The constants
are chosen before the group. -/
theorem group_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (G : Type u) [AddCommGroup G] [Finite G],
        1 < Nat.card G → Odd (Nat.card G) →
          c * (log (Nat.card G).minFac)^2 ≤ minimum G ∧
          (minimum G : ℝ) ≤ C * (log (Nat.card G).minFac)^2 :=
  group_order_of_traces hasTraces

/-- Theorem 1.1 for all odd primes, with the natural logarithm. -/
theorem prime_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
      c * (log p)^2 ≤ m p ∧ (m p : ℝ) ≤ C * (log p)^2 :=
  prime_order_of_group_order group_order

end Green27
