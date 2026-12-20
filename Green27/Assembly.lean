import Green27.Ledger

/-! From a partition and its finite covers to two-sided bounds on the minimum. -/

universe u
open Real
open scoped Pointwise
noncomputable section
namespace Green27

/-- Uniformity of the construction required in Sections 5–6. The estimates
on the images of the short lists use H, chosen before the cutoff J. -/
def HasDecompositions : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ J : ℕ, 10 ≤ J →
    ∃ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (G : Type u) [AddCommGroup G] [Finite G] [DecidableEq G],
        1 < Nat.card G → Odd (Nat.card G) →
        ∀ (A : Finset G), 0 ∈ A → NoUniqueSums A → N ≤ A.card →
          4 * (K A.card : ℝ) < log (Nat.card G).minFac →
          ∀ t : ℕ, AtScale A (K A.card) t →
            (K A.card : ℝ) < E A t * √((K A.card : ℝ)/t) →
            (K A.card : ℝ)/t ≤ (log A.card)^2 →
            Nonempty (Decomposition A (K A.card) t J H C)

/-- The target of the finite-group part of Theorem 1.1. -/
def GroupOrder : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (G : Type u) [AddCommGroup G] [Finite G],
      1 < Nat.card G → Odd (Nat.card G) →
      c₁ * (log (Nat.card G).minFac)^2 ≤ minimum G ∧
      (minimum G : ℝ) ≤ c₂ * (log (Nat.card G).minFac)^2

/-- The target of the prime-order part of Theorem 1.1. -/
def PrimeOrder : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
    c₁ * (log p)^2 ≤ m p ∧ (m p : ℝ) ≤ c₂ * (log p)^2

theorem group_order_of_decompositions (hd : HasDecompositions.{u}) : GroupOrder.{u} := by
  obtain ⟨H,_,h⟩ := hd
  obtain ⟨J,hJ,hsmall⟩ := dyadic_tail (4*H)
  obtain ⟨N,C,hc,dec⟩ := h J hJ
  have hsc : 1 ≤ scaleConstant C := by
    unfold scaleConstant
    linarith [log_nonneg (by linarith : 1 ≤ C+1)]
  apply order_of_scale_estimate (N:=N) hsc
  intro G _ _ _ hn ho A ha hu hN hp t hs ht hlog
  obtain ⟨d⟩ := dec G hn ho A ha hu hN hp t hs ht hlog
  exact d.estimate hc hsmall hs.1 hs.2.1

theorem prime_order_of_group_order (h : GroupOrder.{0}) : PrimeOrder := by
  obtain ⟨c,C,hc,hC,bounds⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  intro p hp hp3
  have : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have he := bounds (ZMod p) (by simpa using hp.one_lt) (by simpa using ho)
  simpa only [Nat.card_zmod,hp.minFac_eq,m] using he

theorem prime_order_of_decompositions (hd : HasDecompositions.{0}) : PrimeOrder :=
  prime_order_of_group_order (group_order_of_decompositions hd)

end Green27
