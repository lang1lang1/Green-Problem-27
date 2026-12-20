import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card

/-! A unique cross-sum in a small rectangle in any finite abelian group. -/

open Finset
namespace Green27.Rectangle
variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma coordinate {x y : G} (h : x ≠ y) :
    ∃ q : ℕ, 1 < q ∧ ∃ f : G →+ ZMod q, f x ≠ f y := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  by_contra! hc
  apply h
  apply e.injective
  apply DirectSum.ext
  intro i
  exact hc (n i) (hn i)
    ((DirectSum.component ℤ ι (fun j => ZMod (n j)) i).toAddMonoidHom.comp e.toAddMonoidHom)

private lemma quarter {a b q : ℕ} (hq : 0 < q) (h : 4*a/q = 4*b/q) :
    -(q:ℤ) < 4 * ((a:ℤ) - b) ∧ 4 * ((a:ℤ) - b) < q := by
  have ha := Nat.div_mul_le_self (4*a) q
  have hb := Nat.div_mul_le_self (4*b) q
  have ha' := Nat.lt_div_mul_add (a:=4*a) hq
  have hb' := Nat.lt_div_mul_add (a:=4*b) hq
  rw [h] at ha ha'
  omega

private lemma separate (S : Finset G) (hS : 4^S.card < (Nat.card G).minFac)
    {x y : G} (hne : x ≠ y) :
    ∃ w : G → ℤ, w x ≠ w y ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b = c+d → w a+w b = w c+w d := by
  classical
  obtain ⟨q,hq,f,hf⟩ := coordinate hne
  have hq' : 0 < q := by omega
  have : NeZero q := ⟨hq'.ne'⟩
  let P := (Nat.card G).minFac
  let bin : Fin P → S → Fin 4 := fun a z =>
    ⟨4 * (a.val • f z).val / q, (Nat.div_lt_iff_lt_mul hq').mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by decide))⟩
  obtain ⟨i,j,ij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hS)
  obtain ⟨a,b,hab,hbin⟩ : ∃ a b : Fin P, b.val < a.val ∧ bin a = bin b := by
    rcases lt_or_gt_of_ne ij with h|h
    · exact ⟨j,i,h,he.symm⟩
    · exact ⟨i,j,h,he⟩
  let m := a.val - b.val
  let w : G → ℤ := fun z => ((a.val • f z).val:ℤ) - (b.val • f z).val
  have cast (z : G) : (w z : ZMod q) = m • f z := by
    simp only [w, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    apply sub_eq_iff_eq_add.mpr
    rw [← add_nsmul, Nat.sub_add_cancel hab.le]
  have bound (z : G) (hz : z ∈ S) : -(q:ℤ) < 4 * w z ∧ 4 * w z < q :=
    quarter hq' (congrArg Fin.val (congrFun hbin ⟨z,hz⟩))
  refine ⟨w, ?_, ?_⟩
  · intro h
    have h0 : m • f (x-y) = 0 := by rw [map_sub,smul_sub,← cast,← cast,h,sub_self]
    have h1 : addOrderOf (f (x-y)) ≠ 1 := by
      rw [Ne,AddMonoid.addOrderOf_eq_one_iff,map_sub,sub_eq_zero]
      exact hf
    have h2 := addOrderOf_pos (f (x-y))
    have hd : addOrderOf (f (x-y)) ∣ Nat.card G :=
      addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul,card_nsmul_eq_zero',map_zero])
    have hp : P ≤ m := (Nat.minFac_le_of_dvd (by omega) hd).trans
      (addOrderOf_le_of_nsmul_eq_zero (Nat.sub_pos_of_lt hab) h0)
    exact (a.isLt.not_ge (hp.trans (Nat.sub_le _ _)))
  · intro u hu v hv r hr s hs h
    have hd : (q:ℤ) ∣ w u+w v-(w r+w s) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
      rw [Int.cast_sub,Int.cast_add,Int.cast_add,cast,cast,cast,cast,
        ← smul_add,← smul_add,← map_add,← map_add,h,sub_self]
    apply sub_eq_zero.mp
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      have := bound u hu
      have := bound v hv
      have := bound r hr
      have := bound s hs
      omega)


variable [DecidableEq G]

/-- Restrict to maximizers on both sides and repeat on a smaller rectangle. -/
theorem cross_sum (I J : Finset G) (hi : I.Nonempty) (hj : J.Nonempty)
    (hsmall : 4^(I ∪ J).card < (Nat.card G).minFac) :
    ∃ a ∈ I, ∃ b ∈ J, ∀ c ∈ I, ∀ d ∈ J, a+b = c+d → a = c ∧ b = d := by
  by_cases h : I.card ≤ 1 ∧ J.card ≤ 1
  · obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := hj
    exact ⟨a,ha,b,hb,fun _ hc _ hd _ =>
      ⟨card_le_one.mp h.1 _ ha _ hc, card_le_one.mp h.2 _ hb _ hd⟩⟩
  obtain ⟨x,y,hxy,hm⟩ : ∃ x y, x ≠ y ∧ (x ∈ I ∧ y ∈ I ∨ x ∈ J ∧ y ∈ J) := by
    rcases lt_or_ge 1 I.card with hi'|hi'
    · obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp hi'
      exact ⟨x,y,he,.inl ⟨hx,hy⟩⟩
    · obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp (show 1 < J.card by omega)
      exact ⟨x,y,he,.inr ⟨hx,hy⟩⟩
  obtain ⟨w,hne,hw⟩ := separate _ hsmall hxy
  obtain ⟨u,hu,hmax⟩ := I.exists_max_image w hi
  obtain ⟨v,hv,kmax⟩ := J.exists_max_image w hj
  let U := I.filter (fun z => w z = w u)
  let V := J.filter (fun z => w z = w v)
  have hu' : U.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  have hv' : V.Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  have hU : U ⊆ I := filter_subset _ _
  have hV : V ⊆ J := filter_subset _ _
  have hlt : U.card + V.card < I.card + J.card := by
    by_contra! hn
    have heU := eq_of_subset_of_card_le hU (by have := card_le_card hV; omega)
    have heV := eq_of_subset_of_card_le hV (by have := card_le_card hU; omega)
    apply hne
    rcases hm with ⟨hx,hy⟩|⟨hx,hy⟩
    · rw [← heU] at hx hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · rw [← heV] at hx hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hs : 4^(U ∪ V).card < (Nat.card G).minFac :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide)
      (card_le_card (union_subset_union hU hV))) hsmall
  obtain ⟨a,ha,b,hb,huniq⟩ := cross_sum U V hu' hv' hs
  refine ⟨a,hU ha,b,hV hb,?_⟩
  intro c hc d hd he
  have hz := hw a (mem_union_left _ (hU ha)) b (mem_union_right _ (hV hb))
    c (mem_union_left _ hc) d (mem_union_right _ hd) he
  rw [(mem_filter.mp ha).2,(mem_filter.mp hb).2] at hz
  have := hmax c hc
  have := kmax d hd
  exact huniq c (mem_filter.mpr ⟨hc,by omega⟩) d (mem_filter.mpr ⟨hd,by omega⟩) he
termination_by I.card + J.card

/-- A row preserving its sum and changing its unordered pair must leave
the rectangle at some input. The constant 4 suffices in the large-order case. -/
theorem exit_pair {k : ℕ} (I J : Finset G) (hi : I.Nonempty) (hj : J.Nonempty)
    (hi' : I.card < k) (hj' : J.card < k)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac) :
    ∃ a ∈ I, ∃ b ∈ J, ∀ c d : G, a+b = c+d →
      ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c)) → ¬ ((c∈I ∧ d∈J) ∨ (d∈I ∧ c∈J)) := by
  have hsmall : 4^(I ∪ J).card < (Nat.card G).minFac := by
    have hcard : ((I ∪ J).card:ℝ) ≤ 2 * k := by
      exact_mod_cast (show (I ∪ J).card ≤ 2*k by have := card_union_le I J; omega)
    have hlog : Real.log 4 ≤ 2 := by
      have htwo := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
      linarith
    have h : (4:ℝ)^(I ∪ J).card < (Nat.card G).minFac := by
      apply lt_of_not_ge
      intro hge
      have hq := Real.log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _)) hge
      rw [Real.log_pow] at hq
      nlinarith [Nat.cast_nonneg (α:=ℝ) (I ∪ J).card]
    exact_mod_cast h
  obtain ⟨a,ha,b,hb,he⟩ := cross_sum I J hi hj hsmall
  refine ⟨a,ha,b,hb,?_⟩
  rintro c d hs hn (⟨hc,hd⟩|⟨hd,hc⟩)
  · exact hn (.inl (he c hc d hd hs))
  · exact hn (.inr (he d hd c hc (hs.trans (add_comm _ _))))

end Green27.Rectangle
