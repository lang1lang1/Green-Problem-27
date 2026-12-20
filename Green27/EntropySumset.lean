import Green27.Canonical
import Green27.Dyadic
import Green27.EntropyInformation

/-! Fixed-length canonical multisets and the entropy-to-cardinality step. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Green27.Entropy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A : Finset G} {n s : ℕ}

private theorem sum_mem (S : Multiset G) (hs : ∀ x ∈ S, x ∈ A) :
    S.sum ∈ S.card • A := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    rw [Multiset.card_cons, succ_nsmul, Multiset.sum_cons,add_comm a]
    exact mem_add.mpr ⟨_,ih (fun x hx => hs _ (Multiset.mem_cons.mpr (Or.inr hx))),
      a,hs a (by simp),rfl⟩

private theorem representation (x : G) (hx : x ∈ n • A) :
    ∃ u : Multiset G, u.card = n ∧ (∀ y ∈ u, y ∈ A) ∧ u.sum = x := by
  induction n generalizing x with
  | zero =>
    have he : x = 0 := by simpa using hx
    exact ⟨0,by simp,by simp,by simp [he]⟩
  | succ n ih =>
    rw [succ_nsmul] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    obtain ⟨S,hc,hm,rfl⟩ := ih u hu
    exact ⟨v ::ₘ S,by simp [hc],fun y hy => (Multiset.mem_cons.mp hy).elim
      (fun h => h.symm ▸ hv) (hm y),by simp [add_comm]⟩

section Canonical
variable [Fintype G]

private def profile (M : Multiset G) : Lex (Fin (Fintype.card G) → ℕ) :=
  toLex fun i => M.count ((Fintype.equivFin G).symm i)

private def Fixed (A : Finset G) (M : Multiset G) :=
  (∀ x ∈ M, x ∈ A) ∧ ∀ T : Multiset G, (∀ x ∈ T, x ∈ A) →
    T.card = M.card → T.sum = M.sum → profile T ≤ profile M

private lemma exists_fixed (x : G) (hx : x ∈ n • A) :
    ∃ M : Multiset G, Fixed A M ∧ M.card = n ∧ M.sum = x := by
  classical
  let W := univ.filter fun M : Sym G n => (∀ y ∈ M.val, y ∈ A) ∧ M.val.sum = x
  have hW : W.Nonempty := by
    obtain ⟨M,hc,hm,he⟩ := representation x hx
    exact ⟨⟨M,hc⟩, mem_filter.mpr ⟨mem_univ _,hm,he⟩⟩
  obtain ⟨M,hM,hmax⟩ := W.exists_max_image (fun M => profile M.val) hW
  obtain ⟨hm,he⟩ := (mem_filter.mp hM).2
  refine ⟨M.val, ⟨hm,?_⟩, M.property, he⟩
  intro T ht hcard hsum
  exact hmax ⟨T,hcard.trans M.property⟩ (mem_filter.mpr ⟨mem_univ _,ht,hsum.trans he⟩)

private lemma fixed_sub {M T : Multiset G} (hm : Fixed A M) (ht : T ≤ M) :
    Fixed A T := by
  refine ⟨fun x hx => hm.1 x (Multiset.mem_of_le ht hx),?_⟩
  intro U hu hc he
  obtain ⟨R,rfl⟩ := Multiset.le_iff_exists_add.mp ht
  have hmem : ∀ x ∈ U + R, x ∈ A := by
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (hu x)
      (fun hr => hm.1 x (Multiset.mem_add.mpr (Or.inr hr)))
  have h := hm.2 (U+R) hmem (by simp [hc]) (by simp [he])
  apply le_of_not_gt
  rintro ⟨i,hi,hlt⟩
  apply h.not_gt
  refine ⟨i, fun j hj => ?_,?_⟩
  · exact (Multiset.count_add _ _ _).trans
      ((congrArg (· + _) (hi j hj)).trans (Multiset.count_add _ _ _).symm)
  · unfold profile at *
    simp only [Multiset.count_add]
    exact Nat.add_lt_add_right hlt _

private lemma fixed_unique {M T : Multiset G} (hm : Fixed A M) (ht : Fixed A T)
    (hc : M.card = T.card) (he : M.sum = T.sum) : M = T := by
  have eq := (ht.2 _ hm.1 hc he).antisymm (hm.2 _ ht.1 hc.symm he.symm)
  apply Multiset.ext.mpr
  intro x
  have hm' := congrFun (toLex_inj.mp eq) (Fintype.equivFin G x)
  simpa using hm'

end Canonical

/-- Every support has size s and all its subsets are recovered uniquely
from their size and sum, even across different supports. -/
structure Layer (A : Finset G) (n s : ℕ) (𝓑 : Finset (Finset G)) : Prop where
  size : s ≤ n
  nonempty : 𝓑.Nonempty
  members : ∀ X ∈ 𝓑, X ⊆ A ∧ X.card = s
  unique : ∀ X ∈ 𝓑, ∀ Y ∈ 𝓑, ∀ U ⊆ X, ∀ V ⊆ Y, U.card = V.card →
    (∑ x ∈ U, x) = (∑ y ∈ V, y) → U = V
  bound : (n • A).card ≤ (n+1) * 𝓑.card * 2^n

theorem exists_layer [Finite G] (A : Finset G) (ha : A.Nonempty) (n : ℕ) :
    ∃ s 𝓑, Layer A n s 𝓑 := by
  classical
  let _ := Fintype.ofFinite G
  let B := fun i => A.powerset.filter (fun X => X.card = i ∧ Fixed A X.val)
  let cover := fun i : ℕ => (B i).biUnion (fun X => ((n-i) • X).image (X.val.sum + ·))
  have hB (i) (X) : X ∈ B i ↔ X ⊆ A ∧ X.card = i ∧ Fixed A X.val := by
    simp only [B, mem_filter, mem_powerset]
  have hcover : n • A ⊆ (range (n+1)).biUnion cover := by
    intro x hx
    obtain ⟨M,hm,hc,rfl⟩ := exists_fixed x hx
    let X := M.toFinset
    have hX : X.val ≤ M := Multiset.dedup_le _
    have hle := M.toFinset_card_le
    have hmem : X ∈ B X.card := by
      apply (hB _ _).mpr
      exact ⟨fun y hy => hm.1 y (Multiset.mem_toFinset.mp hy),rfl,fixed_sub hm hX⟩
    refine mem_biUnion.mpr ⟨X.card,mem_range.mpr (by unfold X; omega),?_⟩
    refine mem_biUnion.mpr ⟨X,hmem,mem_image.mpr ⟨(M-X.val).sum,?_,?_⟩⟩
    · have hm' : ∀ y ∈ M-X.val, y ∈ X :=
        fun y hy => Multiset.mem_toFinset.mpr
          (Multiset.mem_of_le (Multiset.sub_le_self _ _) hy)
      have hs := sum_mem _ hm'
      rw [Multiset.card_sub hX,hc] at hs
      exact hs
    · rw [← Multiset.sum_add, add_comm, Multiset.sub_add_cancel hX]
  obtain ⟨s,hs,hmax⟩ := (range (n+1)).exists_max_image (fun i => (B i).card)
    ⟨0, mem_range.mpr (by omega)⟩
  have hsize : (n • A).card ≤ (n+1)*(B s).card*2^n := by
    apply ((card_le_card hcover).trans card_biUnion_le).trans
    calc
      _ ≤ ∑ _ ∈ range (n+1), (B s).card * 2^n := by
        apply sum_le_sum
        intro i hi
        apply (card_biUnion_le (s := B i)).trans
        calc
          _ ≤ ∑ _ ∈ B i, 2^n := by
            apply sum_le_sum
            intro X hx
            apply (card_image_le.trans (card_iterated_le _ _)).trans
            apply (Nat.choose_le_two_pow _ _).trans
            apply Nat.pow_le_pow_right (by decide)
            have hcard := ((hB i X).mp hx).2.1
            have := mem_range.mp hi
            omega
          _ ≤ _ := by
            rw [sum_const,smul_eq_mul]
            exact Nat.mul_le_mul_right _ (hmax _ hi)
      _ = _ := by rw [sum_const, smul_eq_mul, card_range, Nat.mul_assoc]
  have hne : (B s).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero,zero_mul] at hsize
    exact (card_pos.mpr ha.nsmul).not_ge hsize
  refine ⟨s,B s, Nat.le_of_lt_succ (mem_range.mp hs),hne,?_,?_,hsize⟩
  · intro X h
    exact ⟨((hB _ _).mp h).1, ((hB _ _).mp h).2.1⟩
  · intro X hx Y hy U hu T ht hcard hsum
    apply val_inj.mp
    exact fixed_unique (fixed_sub ((hB _ _).mp hx).2.2 (val_le_iff.mpr hu))
      (fixed_sub ((hB _ _).mp hy).2.2 (val_le_iff.mpr ht))
      hcard (U.sum_val.trans (hsum.trans T.sum_val.symm))

variable {Ω α : Type*} [Fintype Ω] [DecidableEq α] {𝓑 : Finset (Finset G)}

theorem Layer.sample_card (h : Layer A n s 𝓑) (X W : Ω → Finset G)
    (hx : ∀ ω, X ω ∈ 𝓑) {k : ℕ} (hw : ∀ ω, W ω ⊆ X ω ∧ (W ω).card = k) :
    (outcomes W).card ≤ (k • A).card := by
  apply card_le_card_of_injOn (fun U => U.val.sum)
  · intro U hu
    obtain ⟨ω,-,rfl⟩ := mem_image.mp hu
    rw [← (hw ω).2]
    exact sum_mem (W ω).val (fun _ ha => (h.members _ (hx ω)).1 ((hw ω).1 ha))
  · intro U hu T ht e
    obtain ⟨i,-,rfl⟩ := mem_image.mp hu
    obtain ⟨j,-,rfl⟩ := mem_image.mp ht
    exact h.unique _ (hx i) _ (hx j) _ (hw i).1 _ (hw j).1 ((hw i).2.trans (hw j).2.symm)
      ((W i).sum_val.symm.trans (e.trans (W j).sum_val))

theorem Layer.log_card (h : Layer A n s 𝓑) (ha : A.Nonempty) :
    Real.log (n • A).card ≤ Real.log ((n:ℝ)+1) + Real.log 𝓑.card + n * Real.log 2 := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr (show (n • A).Nonempty from ha.nsmul))
  have hb := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr h.nonempty)
  have hh := Real.log_le_log hn (Nat.cast_le.mpr h.bound)
  push_cast at hh
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hh

/-- Start uniformly on a support layer. The sample is recovered from
its sum, and the full support from the list, partner sum and total error. -/
theorem Layer.sumset_entropy (h : Layer A n s 𝓑) (ha : A.Nonempty)
    (P : Walk.Law Ω) (X W : Ω → Finset G) (Y : Ω → α)
    (Z U : Ω → G) (readOut : α → G)
    (hx : ∀ ω, X ω ∈ 𝓑) (hunif : ∀ ω, mass P X (X ω) = ((𝓑.card:ℝ))⁻¹)
    {k : ℕ} (hw : ∀ ω, W ω ⊆ X ω ∧ (W ω).card = k)
    (F : Finset G) (hu : ∀ ω, U ω ∈ F)
    (he : ∀ ω, (∑ x ∈ X ω, x) = readOut (Y ω) - Z ω + U ω) :
    Real.log (n • A).card ≤ Real.log ((n:ℝ)+1) + n * Real.log 2 +
      Real.log (k • A).card + condInfo P X Y W + H P Z + Real.log F.card := by
  have hX : H P X = Real.log 𝓑.card := by
    unfold H
    simp_rw [hunif, ← sum_mul, P.total, one_mul, Real.log_inv, neg_neg]
  have dec : ∀ i j, Y i = Y j → Z i = Z j → U i = U j → X i = X j := by
    intro i j hy hz hu'
    have hi := (h.members _ (hx i)).2
    have hj := (h.members _ (hx j)).2
    exact h.unique _ (hx i) _ (hx j) _ Subset.rfl _ Subset.rfl
      (hi.trans hj.symm) (by rw [he i, he j, hy,hz,hu'])
  have hwlog := Real.log_le_log (Nat.cast_pos.mpr (outcome_card_pos P W))
    (Nat.cast_le.mpr (h.sample_card X W hx hw))
  have hsub : outcomes U ⊆ F := by
    intro u hu'
    obtain ⟨ω,-,rfl⟩ := mem_image.mp hu'
    exact hu ω
  have hulog := Real.log_le_log (Nat.cast_pos.mpr (outcome_card_pos P U))
    (Nat.cast_le.mpr (card_le_card hsub))
  have hm := support_entropy P X Y W Z U dec
  linarith only [hX, h.log_card ha, hm, hwlog, hulog]

end Green27.Entropy
