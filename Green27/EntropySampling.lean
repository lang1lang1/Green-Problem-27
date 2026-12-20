import Green27.Walk
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity

/-!
Section 4.1. Sampling without replacement. The unnormalized variance is
computed by counting how often one or two prescribed indices occur.
-/

noncomputable section
open Finset

namespace Green27.Entropy

variable {ι : Type*} {X : Finset ι} {k : ℕ}

private theorem incidence (hk : 1 ≤ k) (f : ι → ℝ) :
    ∑ S ∈ X.powersetCard k, ∑ i ∈ S, f i =
      ((X.card - 1).choose (k - 1) : ℝ) * ∑ i ∈ X, f i := by
  classical
  calc
    _ = ∑ S ∈ X.powersetCard k, ∑ i ∈ X, if i ∈ S then f i else 0 := by
      apply sum_congr rfl
      intro S hS
      rw [sum_ite_mem, inter_eq_right.mpr (mem_powersetCard.mp hS).1]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h := card_filter_powersetCard_subset {i} X k (by simpa) (by simpa)
      simpa using congrArg (fun n : ℕ => (n : ℝ) * f i) h

/-- Exact finite-population variance for centered weights. -/
theorem sample_sq (hk : 2 ≤ k) (f : ι → ℝ) (hf : ∑ i ∈ X, f i = 0) :
    ∑ S ∈ X.powersetCard k, (∑ i ∈ S, f i)^2 =
      (((X.card - 1).choose (k - 1) : ℝ) - ((X.card - 2).choose (k - 2) : ℝ)) *
        ∑ i ∈ X, (f i)^2 := by
  classical
  let a : ℝ := (X.card - 1).choose (k - 1)
  let b : ℝ := (X.card - 2).choose (k - 2)
  calc
    _ = ∑ S ∈ X.powersetCard k, ∑ i ∈ X, ∑ j ∈ X,
          if ({i,j} : Finset ι) ⊆ S then f i * f j else 0 := by
      apply sum_congr rfl
      intro S hS
      have hsub := (mem_powersetCard.mp hS).1
      rw [← inter_eq_right.mpr hsub, ← sum_ite_mem, sq, sum_mul_sum]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      by_cases hi' : i ∈ S <;> by_cases hj' : j ∈ S <;> simp [insert_subset_iff,hi,hj,hi',hj']
    _ = ∑ i ∈ X, ∑ j ∈ X,
          (b * f i * f j + (if i = j then (a-b) * (f i)^2 else 0)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hpair : ({i,j} : Finset ι) ⊆ X := by simp [insert_subset_iff,hi, hj]
      have hsize : ({i,j} : Finset ι).card ≤ k := by
        by_cases e : i = j
        · simp [e]; omega
        · rw [card_pair e]; exact hk
      rw [card_filter_powersetCard_subset {i,j} X k hpair hsize]
      by_cases e : i = j
      · subst j
        simp only [insert_eq_of_mem (mem_singleton_self _), card_singleton, ite_true, a]
        ring
      · rw [card_pair e, ite_eq_right e, add_zero, mul_assoc]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [sum_add_distrib, ← mul_sum, hf, mul_zero, zero_add,
        sum_ite_eq_of_mem _ i (fun _ => (a-b) * (f i)^2) hi]

def mean (X : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ X, f i) / X.card

theorem sample_variance (hk : 2 ≤ k) (hkn : k ≤ X.card)
    (f : ι → ℝ) (B : ℝ) (hf : ∀ i ∈ X, 0 ≤ f i ∧ f i ≤ B) :
    ∑ S ∈ X.powersetCard k, ((∑ i ∈ S, f i) - k * mean X f)^2 ≤
      ((X.powersetCard k).card : ℝ) * k * B * mean X f := by
  have hn : 0 < X.card := by omega
  let m := mean X f
  have hm : (X.card : ℝ) * m = ∑ i ∈ X, f i := by
    unfold m mean
    exact mul_div_cancel₀ _ (by positivity)
  have centered : ∑ i ∈ X, (f i - m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm, sub_self]
  have upper : ∑ i ∈ X, (f i - m)^2 ≤ B * ∑ i ∈ X, f i := by
    calc
      _ = (∑ i ∈ X, f i ^ 2) - 2*m*(∑ i ∈ X, (f i - m)) - (∑ _ ∈ X, m^2) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := by
        rw [centered, mul_zero, sub_zero, mul_sum]
        apply le_trans (sub_le_self _ (sum_nonneg (fun _ _ => sq_nonneg _)))
        exact sum_le_sum fun i hi => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hf i hi).2 (hf i hi).1
  have mass : (X.card : ℝ) * ((X.card-1).choose (k-1) : ℝ) =
      ((X.powersetCard k).card : ℝ) * k := by
    rw [card_powersetCard]
    have he := Nat.add_one_mul_choose_eq (X.card-1) (k-1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
    exact_mod_cast he
  calc
    _ = ∑ S ∈ X.powersetCard k, (∑ i ∈ S, (f i - m))^2 := by
      apply sum_congr rfl
      intro S hS
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hS).2]
    _ ≤ ((X.card-1).choose (k-1) : ℝ) * (B * ∑ i ∈ X, f i) := by
      rw [sample_sq hk _ centered]
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _))
      exact mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _)
    _ = _ := by
      rw [← mass, ← hm]
      unfold m
      ring

private theorem mean_exact (hk : 1 ≤ k) (hkn : k ≤ X.card) (f : ι → ℝ) :
    ∑ S ∈ X.powersetCard k, ((∑ i ∈ S, f i) - k * mean X f) = 0 := by
  have hn : 0 < X.card := by omega
  have mass : (X.card : ℝ) * ((X.card-1).choose (k-1) : ℝ) =
      ((X.powersetCard k).card : ℝ) * k := by
    rw [card_powersetCard]
    have he := Nat.add_one_mul_choose_eq (X.card-1) (k-1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at he
    exact_mod_cast he
  rw [sum_sub_distrib, incidence hk, sum_const, nsmul_eq_mul, ← mul_assoc, ← mass]
  have hn' : 0 < (X.card : ℝ) := by positivity
  unfold mean
  field_simp
  ring

private lemma tangent_ratio {v w L a : ℝ} (hv : 0 < v) (ha : 0 < a)
    (hw : a ≤ w) (hl : 0 < L) :
    (Real.log (v/w) - Real.log L) * (L*v*a) ≤
      (w-v)^2 - a*(w-v) - (L-1)*v*a := by
  have wh := ha.trans_le hw
  have h := Real.log_le_sub_one_of_pos (div_pos (div_pos hv wh) hl)
  rw [Real.log_div (div_pos hv wh).ne' hl.ne'] at h
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  field_simp
  linarith only [mul_nonneg (sq_nonneg (w-v)) (sub_nonneg.mpr hw)]

/-- Sample log-loss for an arbitrary bounded column of output probabilities.
For the application, a = 1/M and B = Δ/(cd). -/
theorem sample_log_loss (hk : 2 ≤ k) (hkn : k ≤ X.card)
    (f : ι → ℝ) (B : ℝ) (hf : ∀ i ∈ X, 0 ≤ f i ∧ f i ≤ B)
    (a : ℝ) (ha : 0 < a) :
    ∑ S ∈ X.powersetCard k, Real.log ((mean X f + a) / (mean S f + a)) ≤
      ((X.powersetCard k).card : ℝ) * Real.log (1 + B / (k*a)) := by
  have hs : ∀ S ⊆ X, 0 ≤ ∑ i ∈ S, f i :=
    fun _ h => sum_nonneg (fun i hi => (hf i (h hi)).1)
  have hm : 0 ≤ mean X f := div_nonneg (hs _ Subset.rfl) (Nat.cast_nonneg _)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  have hB : 0 ≤ B := (hf i hi).1.trans (hf i hi).2
  let v := (k : ℝ) * (mean X f + a)
  let L := 1 + B / (k*a)
  have kp : 0 < (k : ℝ) := by positivity
  have hv : 0 < v := by unfold v; positivity
  have hL : 0 < L := by unfold L; positivity
  have hLa : (L-1)*v*(k*a) = B*v := by
    unfold L
    field_simp
    ring
  have point : ∀ S ∈ X.powersetCard k,
      (Real.log ((mean X f + a) / (mean S f + a)) - Real.log L) * (L*v*(k*a)) ≤
        ((∑ i ∈ S, f i) - k * mean X f)^2 - (k*a)*((∑ i ∈ S, f i) - k * mean X f) - B*v := by
    intro S hS
    have hsub := mem_powersetCard.mp hS
    have hpos : k*a ≤ (∑ i ∈ S, f i) + k*a := le_add_of_nonneg_left (hs S hsub.1)
    have hh := tangent_ratio hv (mul_pos kp ha) hpos hL
    have hd : (∑ i ∈ S, f i) + k*a - v = (∑ i ∈ S, f i) - k * mean X f := by
      unfold v; ring
    have hr : (mean X f + a) / (mean S f + a) = v / ((∑ i ∈ S, f i)+k*a) := by
      rw [← mul_div_mul_left _ _ kp.ne']
      unfold v
      congr 1
      unfold mean
      rw [hsub.2, mul_add, mul_div_cancel₀ _ kp.ne']
    rw [hr]
    rwa [hd, hLa] at hh
  have hsum := sum_le_sum point
  simp_rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  rw [← mul_sum, mean_exact (by omega : 1 ≤ k) hkn f, mul_zero, sub_zero] at hsum
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_left _ (show 0 < L*v*(k*a) by positivity)
  apply le_trans hsum
  apply sub_nonpos.mpr
  apply (sample_variance hk hkn f B hf).trans
  unfold v
  nlinarith only [mul_nonneg (show 0 ≤ ((X.powersetCard k).card : ℝ) * k * B by positivity) ha.le]

end Green27.Entropy
