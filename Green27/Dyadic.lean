import Green27.Scale
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators

open Real Finset
open scoped Pointwise

noncomputable section
namespace Green27

/-- The contribution for frequency 2^j, apart from the common constant and E(t). -/
def psi (j : ℕ) : ℝ := (1 + log ((2^j : ℕ) : ℝ))^2 / √((2^j : ℕ) : ℝ)

theorem psi_nonneg (j : ℕ) : 0 ≤ psi j := by unfold psi; positivity

private lemma sqrt_pow_two (n : ℕ) : √((2:ℝ)^n) = √2 ^ n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),h]

theorem psi_summable : Summable psi := by
  let r := (√2)⁻¹
  have hr : ‖r‖ < 1 := by
    have h : (1:ℝ) < √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
    rw [Real.norm_eq_abs,abs_of_pos (by unfold r; positivity)]
    exact inv_lt_one_of_one_lt₀ h
  have hf := (summable_geometric_of_norm_lt_one hr).add
    (summable_pow_mul_geometric_of_norm_lt_one 2 hr)
  apply Summable.of_nonneg_of_le psi_nonneg _ (hf.mul_left 2)
  intro j
  change psi j ≤ 2 * (r^j + (j:ℝ)^2 * r^j)
  unfold psi r
  push_cast
  rw [log_pow,sqrt_pow_two,div_eq_mul_inv,inv_pow]
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hlog' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (x:=2) (by norm_num)]
  have h : (1+(j:ℝ)*log 2)^2 ≤ 2*(1+(j:ℝ)^2) := by
    have he := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) j) hlog'
    have hp := pow_le_pow_left₀ (show 0 ≤ 1 + (j:ℝ)*log 2 by positivity)
      (show 1 + (j:ℝ)*log 2 ≤ 1 + j by linarith) 2
    nlinarith [sq_nonneg ((j:ℝ)-1)]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((√2)^j)⁻¹)).trans (by apply le_of_eq; ring)

/-- One cutoff suffices for every finite collection of higher levels. -/
theorem dyadic_tail (C : ℝ) :
    ∃ J : ℕ, 10 ≤ J ∧ ∀ s : Finset ℕ, (∀ i ∈ s, J ≤ i) →
      C * ∑ j ∈ s, psi j ≤ 1/4 := by
  obtain ⟨u,hu⟩ := summable_iff_vanishing_norm.mp (psi_summable.mul_left C)
    (1/4) (by norm_num)
  refine ⟨max 10 (u.sup id + 1),le_max_left _ _,?_⟩
  intro s hs
  have hd : Disjoint s u := by
    apply disjoint_left.mpr
    intro i hi he
    have hi' : i ≤ u.sup id := le_sup (f := id) he
    exact (Nat.not_succ_le_self _)
      ((le_max_right _ _).trans ((hs i hi).trans hi'))
  rw [mul_sum]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (hu s hd).le)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Stars and bars for an iterated sumset. -/
theorem card_iterated_le (Q : Finset G) (t : ℕ) :
    (t • Q).card ≤ (Q.card+t-1).choose t := by
  classical
  let v {n : ℕ} (u : Sym Q n) := ((u : Multiset Q).map (fun x => x.val)).sum
  have cover : ∀ (n : ℕ), ∀ x ∈ n • Q, ∃ u : Sym Q n, v u = x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hx' : x = 0 := by simpa using hx
      refine ⟨Sym.mk 0 rfl, ?_⟩
      change ((0 : Multiset Q).map (fun x => x.val)).sum = x
      simp [hx']
    | succ n ih =>
      intro x hx
      rw [succ_nsmul] at hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      obtain ⟨u,rfl⟩ := ih a ha
      refine ⟨Sym.cons ⟨b,hb⟩ u,?_⟩
      simp [v,Sym.coe_cons,add_comm]
  have h : (t • Q).card ≤ (univ : Finset (Sym Q t)).card :=
    Finset.card_le_card_of_surjOn (fun u : Sym Q t => v u) fun x hx => by
      obtain ⟨u,hu⟩ := cover t x hx
      exact ⟨u,mem_univ _,hu⟩
  simpa only [card_univ,Sym.card_sym_eq_choose,Fintype.card_coe] using h

theorem representatives_bound (Q : Finset G) {t : ℕ} {C h : ℝ} (ht : 1 ≤ t)
    (hc : 1 ≤ C) (hh : 1 ≤ h) (hQ : (Q.card:ℝ) ≤ C * t * h^2) :
    E Q t ≤ (3 + log (C+1)) * t * (1+log h) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hh' : 0 < h := by linarith
  have hc' : 0 < C+1 := by linarith
  let x := (C+1) * h^2
  have hx : 0 < x := by unfold x; positivity
  have hc0 : ((Q.card+t-1:ℕ) : ℝ) ≤ x*t := by
    have h1 : (t:ℝ) ≤ h^2 * t := le_mul_of_one_le_left ht'.le (one_le_pow₀ hh)
    have h2 : ((Q.card+t-1:ℕ) : ℝ) ≤ (Q.card:ℝ)+t := by exact_mod_cast Nat.sub_le _ _
    unfold x
    linarith
  have hcard : ((t • Q).card:ℝ) ≤ x^t * exp t := by
    calc
      _ ≤ (((Q.card+t-1).choose t : ℕ) : ℝ) := by exact_mod_cast card_iterated_le Q t
      _ ≤ ((Q.card+t-1:ℕ) : ℝ)^t / (t.factorial:ℝ) := Nat.choose_le_pow_div _ _
      _ ≤ (x*t)^t / (t.factorial:ℝ) := by gcongr
      _ = x^t * ((t:ℝ)^t / (t.factorial:ℝ)) := by rw [mul_pow,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp _ ht'.le t) (by positivity)
  have hc1 := log_nonneg (show 1 ≤ C+1 by linarith)
  have hh1 := log_nonneg hh
  unfold E
  by_cases h0 : (t • Q).card = 0
  · rw [h0,Nat.cast_zero,log_zero]
    positivity
  apply (log_le_log (by positivity) hcard).trans
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow]
  have hx' : log x = log (C+1) + 2 * log h := by
    unfold x
    rw [log_mul (by positivity) (by positivity),log_pow]
    norm_num
  rw [hx']
  have hg := mul_nonneg (mul_nonneg hc1 ht'.le) hh1
  nlinarith [mul_nonneg ht'.le hh1]

end Green27
