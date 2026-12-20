import Green27.Dyadic
import Green27.Mixed

/-! Counting signed differences before taking logarithms (Section 7). -/

open Real Finset
open scoped Pointwise

noncomputable section
namespace Green27

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [AddCommGroup G] [DecidableEq G] in
theorem log_mono {A B : Finset G} (h : A ⊆ B) : log A.card ≤ log B.card := by
  rcases A.eq_empty_or_nonempty with he|he
  · simpa [he] using log_natCast_nonneg B.card
  exact log_le_log (Nat.cast_pos.mpr (card_pos.mpr he)) (Nat.cast_le.mpr (card_le_card h))

theorem log_add (A B : Finset G) :
    log (A+B).card ≤ log A.card + log B.card := by
  rcases (A+B).eq_empty_or_nonempty with he|he
  · simpa [he] using add_nonneg (log_natCast_nonneg A.card) (log_natCast_nonneg B.card)
  have hp := add_nonempty.mp he
  refine (log_le_log (Nat.cast_pos.mpr (card_pos.mpr he))
    (Nat.cast_le.mpr (card_add_le (s:=A) (t:=B)))).trans ?_
  rw [Nat.cast_mul, log_mul (Nat.cast_pos.mpr (card_pos.mpr hp.1)).ne'
    (Nat.cast_pos.mpr (card_pos.mpr hp.2)).ne']

theorem log_sum (s : Finset ℕ) (A : ℕ → Finset G) :
    log (∑ i ∈ s, A i).card ≤ ∑ i ∈ s, log (A i).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (log_add _ _).trans (add_le_add le_rfl ih)

theorem sum_inclusion {s : Finset ℕ} {A B : ℕ → Finset G}
    (h : ∀ i ∈ s, A i ⊆ B i) : (∑ i ∈ s, A i) ⊆ ∑ i ∈ s, B i := by
  induction s using Finset.induction_on with
  | empty => exact fun _ hx => hx
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact add_subset_add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

def higher (s : Finset ℕ) (F : ℕ → Finset G) (z : ℕ) : Finset G :=
  ∑ q ∈ s with z ≤ q, 4 • F q

def demand (s : Finset ℕ) (N L : ℕ → ℕ) (q : ℕ) : ℕ :=
  N q + ∑ z ∈ s with z ≤ q, 4 * L z

/-- Each mixed level z only increases the demand at levels q ≥ z. -/
theorem combine_levels (s : Finset ℕ) (F : ℕ → Finset G) (N L : ℕ → ℕ) :
    (∑ q ∈ s, N q • F q) + (∑ z ∈ s, L z • higher s F z) =
      ∑ q ∈ s, demand s N L q • F q := by
  have he (z : ℕ) : L z • higher s F z =
      ∑ q ∈ s, if z ≤ q then (4 * L z) • F q else 0 := by
    unfold higher
    rw [← sum_filter, smul_sum]
    exact sum_congr rfl fun q _ => (mul_nsmul _ 4 (L z)).symm
  simp_rw [he]
  rw [sum_comm (s:=s) (t:=s) (f:=fun z q => if z ≤ q then (4 * L z) • F q else 0),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  unfold demand
  rw [add_nsmul, sum_smul, sum_filter]

/-- The degree of the resulting polynomial does not depend on the cutoff. -/
theorem demand_le {s : Finset ℕ} {N L : ℕ → ℕ} {t b q : ℕ}
    (hq : 1 ≤ q) (hn : N q ≤ (2^q)^b * t)
    (hl : ∀ z ∈ s, L z ≤ (2^z)^b * t) :
    demand s N L q ≤ (2^q)^(b+4) * t := by
  let u := s.filter (· ≤ q)
  have hu : u.card ≤ q+1 := by
    rw [← Nat.card_Iic]
    exact card_le_card (fun _ h => mem_Iic.mpr (mem_filter.mp h).2)
  have hv : u.card ≤ 2^q := hu.trans Nat.lt_two_pow_self
  have hsum : (∑ z ∈ u, 4*L z) ≤ 2^q * (4*((2^q)^b*t)) := by
    have h := sum_le_card_nsmul u (fun z => 4*L z) (4*((2^q)^b*t)) (by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
      exact Nat.mul_le_mul_left _ ((hl z h₁).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h₂) _))))
    rw [smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hv)
  have htwo : 2 ≤ 2^q := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) hq
  have hfour : 1+4*2^q ≤ (2^q)^4 := by
    have h8 : 8 ≤ (2^q)^3 := Nat.pow_le_pow_left htwo 3
    rw [pow_succ]
    exact le_trans (by omega : 1+4*2^q ≤ 8*2^q) (Nat.mul_le_mul_right _ h8)
  unfold demand
  refine (Nat.add_le_add hn hsum).trans ?_
  rw [pow_add]
  convert Nat.mul_le_mul_right ((2^q)^b*t) hfour using 1 <;> ring

/-- Substitute the mixed covers first, then the original covers. All
copies of the small errors are collected in one sumset. -/
theorem substitute_levels (s : Finset ℕ) (F B Z Y : ℕ → Finset G) (R : Finset G)
    (N L M : ℕ → ℕ)
    (hm : ∀ i ∈ s, N i • B i ⊆ Z i + L i • (R + higher s F i))
    (hf : ∀ i ∈ s, demand s N L i • F i ⊆ Y i + M i • R) :
    (∑ i ∈ s, N i • (F i + B i)) ⊆
      (∑ i ∈ s, Z i) + (∑ i ∈ s, Y i) + ((∑ i ∈ s, L i) + ∑ i ∈ s, M i) • R := by
  have h₁ := sum_inclusion hm
  have h₂ := sum_inclusion hf
  simp_rw [nsmul_add, sum_add_distrib] at h₁ ⊢
  rw [sum_add_distrib] at h₂
  refine (add_subset_add (Finset.Subset.refl _) h₁).trans ?_
  rw [add_comm (∑ i ∈ s, L i • R), ← add_assoc (∑ i ∈ s, Z i),
      ← add_assoc, ← add_assoc (∑ i ∈ s, N i • F i) (∑ i ∈ s, Z i), add_right_comm (∑ i ∈ s, N i • F i) (∑ i ∈ s, Z i),
      combine_levels]
  rw [add_nsmul,sum_smul,sum_smul]
  exact (add_subset_add (add_subset_add h₂ (Finset.Subset.refl _))
    (Finset.Subset.refl _)).trans (le_of_eq (by ac_rfl))

end Green27
