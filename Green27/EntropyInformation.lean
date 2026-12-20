import Green27.EntropyShuffle
import Green27.EntropySampling

/-! Conditional information in shuffles with an auxiliary observation. -/

noncomputable section
open Finset
open scoped Classical

namespace Green27.Entropy
variable {Ω α β γ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma condInfo_comm (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condInfo P X Y Z = condInfo P Y X Z := by
  have he : H P (pair (pair Z Y) X) = H P (pair (pair Z X) Y) := by
    apply le_antisymm <;> apply entropy_mono <;> intro i j h <;>
      simp only [pair, Prod.mk.injEq] at * <;> tauto
  unfold condInfo cond
  rw [he]
  ring

lemma cond_from_mass (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β)
    {D : ℝ} (hd : 0 < D)
    (h : ∀ ω, mass P (pair X Y) (X ω,Y ω) ≤ mass P X (X ω) / D) :
    Real.log D ≤ cond P Y X := by
  have hh : ∀ ω, P.p ω * Real.log (mass P (pair X Y) (pair X Y ω)) ≤
      P.p ω * (Real.log (mass P X (X ω)) - Real.log D) := by
    intro ω
    rw [← Real.log_div (mass_pos P _ _).ne' hd.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (mass_pos P _ _) (h ω)) (P.positive ω).le
  have hs := sum_le_sum (s := univ) (fun ω _ => hh ω)
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, P.total, one_mul] at hs
  unfold cond H
  linarith

section List
variable {L ι : Type*} [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]

lemma list_reference (P : Walk.Law Ω) (W : Ω → α) (Y : Ω → ι → L)
    (ρ : α → L → ℝ) (hp : ∀ w u, 0 < ρ w u)
    (hs : ∀ w ∈ outcomes W, ∑ u, ρ w u = 1) :
    cond P Y W ≤ -∑ ω, P.p ω * ∑ i, Real.log (ρ (W ω) (Y ω i)) := by
  let q (w : α) (y : ι → L) := ∏ i, ρ w (y i)
  have hn : ∀ w y, 0 ≤ q w y := fun _ _ => prod_nonneg fun _ _ => (hp _ _).le
  have hpos : ∀ ω, 0 < q (W ω) (Y ω) := fun _ => prod_pos fun _ _ => hp _ _
  have hsum : ∀ w ∈ outcomes W, ∑ y, q w y ≤ 1 := by
    intro w hw
    unfold q
    rw [← Fintype.prod_sum (κ := fun _ : ι => L) (fun _ u => ρ w u)]
    exact (prod_eq_one (fun _ _ => hs w hw)).le
  have h := conditional_reference P W Y q hn hpos hsum
  have he : ∀ ω, Real.log (q (W ω) (Y ω)) = ∑ i, Real.log (ρ (W ω) (Y ω i)) :=
    fun _ => Real.log_prod fun _ _ => (hp _ _).ne'
  simp_rw [he] at h
  exact h

end List

namespace Shuffle
variable {ι L : Type*} [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι] [Fintype β]

/-- A lower bound D for the reciprocal of the largest conditional atom of
the partner list and permutation, together with a mean weight bound B,
controls the information retained after shuffling. -/
theorem information (P : Walk.Law Ω) (X : Ω → α) (W : Ω → γ)
    (J : Ω → ι → β) (π : Ω → Equiv.Perm (Slot ι)) (Y : Ω → Slot ι → L)
    (eligible : α → ι → β → Prop) (table : α → ι → β → Bool → L)
    (ρ : α → L → ℝ) (hρ : ∀ x a, 0 < ρ x a)
    (σ : γ → L → ℝ) (hσ : ∀ w a, 0 < σ w a)
    (hσs : ∀ w ∈ outcomes W, ∑ u, σ w u = 1)
    (hj : ∀ ω i, eligible (X ω) i (J ω i))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = table (X ω) i (J ω i) b)
    {B D : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hatom : ∀ ω, mass P (pair (pair W X) (pair J π)) ((W ω,X ω),(J ω,π ω)) ≤
      mass P (pair W X) (W ω,X ω) / D)
    (hm : ∑ ω, P.p ω * (∑ i, ∑ c, weight eligible table ρ (X ω, Y ω) i c)
      ≤ (Fintype.card ι : ℝ) * B) :
    condInfo P X Y W ≤ (Fintype.card ι : ℝ) * Real.log B - Real.log D +
      ∑ ω, P.p ω * ∑ a, Real.log (ρ (X ω) (Y ω a) / σ (W ω) (Y ω a)) := by
  have hc := shuffled_entropy P (pair W X) J π Y
    (fun z => eligible z.2) (fun z => table z.2) (fun z => ρ z.2)
    (fun z => hρ z.2) hj hy hB hm
  have hd := cond_from_mass P (pair W X) (pair J π) hD hatom
  have hy' := list_reference P W Y σ hσ hσs
  rw [condInfo_comm]
  unfold condInfo
  have he : ∀ ω a, Real.log (ρ (X ω) (Y ω a) / σ (W ω) (Y ω a)) =
      Real.log (ρ (X ω) (Y ω a)) - Real.log (σ (W ω) (Y ω a)) :=
    fun _ _ => Real.log_div (hρ _ _).ne' (hσ _ _).ne'
  simp_rw [he, sum_sub_distrib, mul_sub, sum_sub_distrib]
  dsimp [pair] at hc hd
  linarith! only [hc,hd,hy']

end Shuffle

/-- The conditional law of W given V is uniform on a nonempty set s(V). -/
structure UniformGiven (P : Walk.Law Ω) (V : Ω → α) (W : Ω → β) (s : α → Finset β) : Prop where
  nonempty : ∀ v ∈ outcomes V, (s v).Nonempty
  law : ∀ v ∈ outcomes V, ∀ w, mass P (pair V W) (v,w) =
    if w ∈ s v then mass P V v / (s v).card else 0

variable {P : Walk.Law Ω} {V : Ω → α} {W : Ω → β} {s : α → Finset β}

lemma UniformGiven.mem (h : UniformGiven P V W s) (ω : Ω) : W ω ∈ s (V ω) := by
  by_contra hn
  have hp : 0 < mass P (pair V W) (V ω, W ω) := mass_pos P _ ω
  rw [h.law _ (realized V ω), ite_eq_right hn] at hp
  exact lt_irrefl _ hp

lemma UniformGiven.average [Fintype β] (h : UniformGiven P V W s)
    (f : α → β → ℝ) (B : ℝ)
    (hf : ∀ v ∈ outcomes V, ∑ w ∈ s v, f v w ≤ (s v).card * B) :
    ∑ ω, P.p ω * f (V ω) (W ω) ≤ B := by
  have hm : ∀ ω, pair V W ω ∈ outcomes V ×ˢ (univ : Finset β) :=
    fun ω => mem_product.mpr ⟨realized V ω, mem_univ _⟩
  calc
    _ = ∑ z ∈ outcomes V ×ˢ (univ : Finset β), mass P (pair V W) z * f z.1 z.2 :=
      (sum_mass_mul P (pair V W) _ hm (fun z => f z.1 z.2)).symm
    _ ≤ ∑ v ∈ outcomes V, mass P V v * B := by
      rw [sum_product]
      apply sum_le_sum
      intro v hv
      have hp : 0 < ((s v).card : ℝ) := by exact_mod_cast card_pos.mpr (h.nonempty v hv)
      have he : ∀ w, mass P (pair V W) (v,w) * f v w =
          if w ∈ s v then (mass P V v / (s v).card) * f v w else 0 := by
        intro w
        rw [h.law v hv]
        split <;> simp
      dsimp
      simp_rw [he, sum_ite_mem, univ_inter, ← mul_sum]
      apply (mul_le_mul_of_nonneg_left (hf v hv)
        (div_nonneg (mass_nonneg _ _ _) hp.le)).trans
      rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
    _ = _ := by rw [← sum_mul, sum_mass, one_mul]

namespace Shuffle

variable {ι L τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
    [Fintype τ] [DecidableEq τ] [Fintype β]

/-- Mix the empirical law on the sampled input indices with a uniform letter. -/
def mix (f : τ → L → ℝ) (a : ℝ) (S : Finset τ) (u : L) :=
  (mean S (fun i => f i u) + a) / 2

omit [DecidableEq L] [Fintype τ] [DecidableEq τ] in
private lemma mix_total (f : τ → L → ℝ) (hf : ∀ i, ∑ u, f i u = 1)
    (a : ℝ) (ha : Fintype.card L * a = 1)
    (S : Finset τ) (hs : 0 < S.card) : ∑ u, mix f a S u = 1 := by
  have hs' : 0 < (S.card : ℝ) := by exact_mod_cast hs
  unfold mix mean
  simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [ha, ← sum_mul, sum_comm]
  simp_rw [hf, sum_const, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hs'.ne']
  norm_num

theorem sample_information (P : Walk.Law Ω) (X W : Ω → Finset τ)
    (J : Ω → ι → β) (π : Ω → Equiv.Perm (Slot ι)) (Y : Ω → Slot ι → L)
    (eligible : Finset τ → ι → β → Prop) (table : Finset τ → ι → β → Bool → L)
    (f : τ → L → ℝ) (hf : ∀ i, ∑ u, f i u = 1)
    {a R : ℝ} (ha : 0 < a) (hu : Fintype.card L * a = 1)
    (hμ : ∀ i u, 0 ≤ f i u ∧ f i u ≤ R)
    {k : ℕ} (hk : 2 ≤ k)
    (hw : UniformGiven P (pair X Y) W (fun z => z.1.powersetCard k))
    (hj : ∀ ω i, eligible (X ω) i (J ω i))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = table (X ω) i (J ω i) b)
    {B D : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hatom : ∀ ω, mass P (pair (pair W X) (pair J π)) ((W ω,X ω),(J ω,π ω)) ≤
      mass P (pair W X) (W ω,X ω) / D)
    (hm : ∑ ω, P.p ω * (∑ i, ∑ c, weight eligible table (mix f a) (X ω, Y ω) i c)
      ≤ (Fintype.card ι : ℝ) * B) :
    condInfo P X Y W ≤ (Fintype.card ι : ℝ) * Real.log B - Real.log D +
      2 * (Fintype.card ι : ℝ) * Real.log (1 + R / (k*a)) := by
  have hp : ∀ S u, 0 < mix f a S u := by
    intro S u
    have hm' : 0 ≤ mean S (fun i => f i u) :=
      div_nonneg (sum_nonneg (fun i _ => (hμ i u).1)) (Nat.cast_nonneg _)
    exact half_pos (add_pos_of_nonneg_of_pos hm' ha)
  have ht : ∀ S ∈ outcomes W, ∑ u, mix f a S u = 1 := by
    intro S hS
    obtain ⟨ω,-,rfl⟩ := mem_image.mp hS
    apply mix_total f hf a hu
    rw [(mem_powersetCard.mp (hw.mem ω)).2]
    omega
  apply (information P X W J π Y eligible table _ hp _ hp ht hj hy hB hD hatom hm).trans
  apply add_le_add le_rfl
  apply hw.average (fun z S => ∑ j, Real.log (mix f a z.1 (z.2 j) / mix f a S (z.2 j)))
  intro z hz
  obtain ⟨T,hT⟩ := hw.nonempty z hz
  have hle : k ≤ z.1.card := by
    obtain ⟨hsub,hk'⟩ := mem_powersetCard.mp hT
    exact hk' ▸ card_le_card hsub
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Slot ι, ((z.1.powersetCard k).card : ℝ) * Real.log (1 + R / (k*a)) := by
      apply sum_le_sum
      intro j _
      unfold mix
      simp_rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact sample_log_loss hk hle _ R (fun i _ => hμ i (z.2 j)) a ha
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_bool]
      push_cast
      ring

end Shuffle

end Green27.Entropy
