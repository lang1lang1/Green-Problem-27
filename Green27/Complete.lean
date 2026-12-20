import Green27.CommonLengths
import Green27.EntropyStage

/-! Finishing each branch of the partition. -/
open Finset Real
open scoped Pointwise
universe u
noncomputable section
namespace Green27
open Elimination Preparation Walk Grouping

def totalCost (J : ℕ) : ℝ := max markAllowance (Entropy.Draw.sourceCost (2^J) 8192)

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    {d : First A} {J t : ℕ} {a : Alphabet G} {R X : Finset G}

theorem finish_source (reg : Regime A.card t J) (hj : 13 ≤ J)
    (hw : 2 * directCost 1 * psi J ≤ 1/4) (hx : a.X = signed X)
    (hs : a.s = Ico J (topLevel A.card t)) (hf : a.F = original d t)
    (hR : early d ⊆ R) (her : ∀ v ≤ 8192*t, E (early d) v ≤ t)
    (h : StageSource d t J X) :
    ExternalSource A R a t J finalDegree 8192 (extraTerms J t) (totalCost J) := by
  have hJ : J ∈ a.s := by rw [hs]; exact mem_Ico.mpr ⟨le_rfl,reg.j_lt⟩
  have hC : Entropy.Draw.sourceCost (2^J) 8192 ≤ totalCost J := le_max_right _ _
  obtain ⟨hl,hL⟩ := all_lengths (t:=t) hj hJ
  obtain ⟨he,he'⟩ := extra_lower hj t
  cases h with
  | empty h =>
    apply ExternalSource.zero
    rw [hx,h]
    simp [signed]
  | direct U V hu h =>
    have hn : 8192*t ≤ 1*(2^J)^1*t := by
      rw [one_mul,pow_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n:=2) (by decide) hj)
    exact direct_source hx hs hf hu h hR hn hw hL he'
  | dense S hr hne hX Δ hp h =>
    have hn : log A.card ≤ t :=
      reg.log_le.trans ((le_self_pow₀ reg.one (by decide : (198:ℕ) ≠ 0)).trans reg.t_lower)
    exact dense_source hx S hr hne hX Δ hp h hR reg.t_large reg.length reg.u_large hn her hl hC
  | pool S U hr hne hX hu hM rows cost =>
    exact pool_source hx hs hf S U hr hne hX hu hM rows cost hR reg.t_large reg.length
      reg.u_large (reg.cost_pool le_rfl) her hl he hC

set_option maxRecDepth 4096 in
theorem complete_stage [Finite G] (s : Grouping.Stage d t J)
    (reg : Regime A.card t J) (hj : 13 ≤ J)
    (hw : 2 * directCost 1 * psi J ≤ 1/4)
    (hn : totalCost J ≤ A.card) (ha : NoUniqueSums A)
    (hp : 4 * (K A.card:ℝ) < Real.log (Nat.card G).minFac)
    (hc : ErrorBound.{u} A.card (totalCost J)) :
    Nonempty (Completion d t J finalDegree (totalCost J)) := by
  have hC : markAllowance ≤ totalCost J := le_max_left _ _
  obtain ⟨T,hz,Q,τ,⟨h⟩,hq⟩ := run_stage s reg hC hn ha hp
  have he := early_cost h reg hC hj hc
  have ho := finish_source (a:=s.alpha T hz) reg hj hw rfl rfl rfl h.row_errors he s.source
  exact ⟨⟨s.alpha T hz,rfl,rfl,Q,64,τ,h,s.pool,s.pool_ne,s.size,s.size_pos,
    s.pool_le,s.mixed,extraTerms J t,fun _ hmem =>
      extra_monotone (mem_Ico.mp hmem).1,hq,ho⟩⟩

theorem cutoff_exists :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, 13 ≤ J ∧ 2 * directCost 1 * psi J ≤ 1/4 := by
  obtain ⟨J₁,_,h⟩ := dyadic_tail (2*directCost 1)
  refine ⟨max 13 J₁,?_⟩
  intro J hj
  have hh : J₁ ≤ J := (le_max_right _ _).trans hj
  exact ⟨(le_max_left _ _).trans hj,by simpa using h {J} (by simpa)⟩

theorem scale_threshold (J : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, totalCost J ≤ (n:ℝ) ∧ ErrorBound.{u} n (totalCost J) ∧
      ∀ t, 1 ≤ t → t ≤ K n → (K n:ℝ)/t ≤ (log n)^2 → Regime n t J := by
  have hC := allowance_le (show markAllowance ≤ totalCost J from le_max_left _ _)
  have hM : 0 < markConstant (totalCost J) finalDegree := by
    unfold markConstant
    linarith [Nat.cast_nonneg (α:=ℝ) (markExponent (totalCost J) finalDegree)]
  obtain ⟨N₁,h₁⟩ := marks_at_scale.{u} hM
  obtain ⟨N₂,h₂⟩ := regime_eventually J
  refine ⟨max ⌈totalCost J⌉₊ (max N₁ N₂),?_⟩
  intro n hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp hn
  exact ⟨Nat.ceil_le.mp ha,h₁ _ ((le_max_left _ _).trans hb),h₂ _ ((le_max_right _ _).trans hb)⟩

end Green27
