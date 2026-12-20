import Green27.Canonical
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The canonical family and its first two levels

Summing the canonical multisets of size at most two gives a bijection with
the sumset. The length bound on the input representation is essential here.
-/

open scoped Pointwise
namespace Green27

variable {G : Type*} [AddCommGroup G] {b : ℕ} {C : Finset G} {f : G → Multiset G}

theorem Ternary.diagonal (h : Ternary C) : Diagonal 3 C := by
  intro x hx
  obtain ⟨u, hu, v, hv, w, hw, he, hne⟩ := h x hx
  refine ⟨u ::ₘ v ::ₘ w ::ₘ 0, by simp, ?_, by simp [hu, hv, hw], ?_⟩
  · simpa [three_nsmul, add_assoc] using he.symm
  · by_cases hux : u = x
    · by_cases hvx : v = x
      · exact ⟨w, by simp, fun hwx => hne ⟨hux, hvx, hwx⟩⟩
      · exact ⟨v, by simp, hvx⟩
    · exact ⟨u, by simp, hux⟩

theorem CanonicalSystem.closure_card_le [DecidableEq G] (h : CanonicalSystem b C f)
    (h0 : 0 ∈ C) : Nat.card (AddSubgroup.closure (C : Set G)) ≤ b ^ (C.card - 1) := by
  let H := AddSubgroup.closure (C : Set G)
  let V := C.erase 0
  let key : H → V → Fin b := fun x y => ⟨(f x.val).count y.val, h.count_lt x.property _⟩
  have hi : Function.Injective key := by
    intro x y he
    apply Subtype.ext
    have hf : f x.val = f y.val := by
      apply Multiset.ext.mpr
      intro z
      by_cases hz : z ∈ V
      · exact congrArg Fin.val (congrFun he ⟨z,hz⟩)
      · have hc (w : H) : z ∉ f w.val := by
          intro hzw
          exact hz (Finset.mem_erase.mpr
            ⟨fun ez => h.avoids_zero w.val w.property (ez ▸ hzw),
              h.supported w.val w.property _ hzw⟩)
        rw [Multiset.count_eq_zero.mpr (hc x), Multiset.count_eq_zero.mpr (hc y)]
    exact (h.value _ x.property).symm.trans
      ((congrArg Multiset.sum hf).trans (h.value _ y.property))
  have hcard : Nat.card (↥V) = C.card - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_erase_of_mem h0]
  have he := Nat.card_le_card_of_injective key hi
  rw [Nat.card_fun, Nat.card_fin, hcard] at he
  exact he

/-- A finite family of multisets closed under taking submultisets. -/
def Hereditary {α : Type*} (F : Finset (Multiset α)) : Prop :=
  ∀ u ∈ F, ∀ v ≤ u, v ∈ F

/-- The canonical multisets of positive length at most two. -/
def lowLevels {α : Type*} (F : Finset (Multiset α)) : Finset (Multiset α) :=
  F.filter fun s => 1 ≤ s.card ∧ s.card ≤ 2

def canonicalFamily [Fintype G] [DecidableEq G] (f : G → Multiset G) : Finset (Multiset G) :=
  Finset.univ.image f

section Counts
variable [Fintype G] [DecidableEq G] (h : CanonicalSystem b C f)
  (hall : ∀ x : G, x ∈ AddSubgroup.closure (C : Set G))

include h hall

theorem CanonicalSystem.family_card : (canonicalFamily f).card = Fintype.card G := by
  have hi : Function.Injective f :=
    fun x y he => (h.value x (hall x)).symm.trans
      ((congrArg Multiset.sum he).trans (h.value y (hall y)))
  rw [canonicalFamily, Finset.card_image_of_injective _ hi, Finset.card_univ]

theorem CanonicalSystem.family_hereditary : Hereditary (canonicalFamily f) := by
  intro u hu v hv
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_image.mpr ⟨v.sum, Finset.mem_univ _, h.hereditary _ (hall x) v hv⟩

theorem CanonicalSystem.family_count_lt (s : Multiset G) (hs : s ∈ canonicalFamily f) (x : G) :
    s.count x < b := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hs
  exact h.count_lt (hall z) x

theorem CanonicalSystem.lowLevels_card (h0 : 0 ∈ C) :
    (lowLevels (canonicalFamily f)).card + 1 = (C + C).card := by
  let L := lowLevels (canonicalFamily f)
  have hi : Set.InjOn Multiset.sum (L : Set (Multiset G)) := by
    intro s hs t ht he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    exact congrArg f ((h.value x (hall x)).symm.trans (he.trans (h.value y (hall y))))
  have he : L.image Multiset.sum = (C+C).erase 0 := by
    ext x
    constructor
    · rintro hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hf, hpos, htwo⟩ := Finset.mem_filter.mp hs
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hf
      have hmem := h.supported _ (hall y)
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hy
        have hle := h.shortest _ (hall y) 0 (by simp) (by rw [← h.value y (hall y), hy]; rfl)
        rw [Multiset.card_zero] at hle
        omega
      · rcases show (f y).card = 1 ∨ (f y).card = 2 by omega with hc|hc
        · obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hc
          exact Finset.mem_add.mpr ⟨z, hmem z (by simp [hz]), 0, h0, by simp [hz]⟩
        · obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.mp hc
          exact Finset.mem_add.mpr ⟨u, hmem u (by simp [huv]), v, hmem v (by simp [huv]),
            by simp [huv]⟩
    · intro hx
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      obtain ⟨u, hu, v, hv, he⟩ := Finset.mem_add.mp hmem
      have htwo := h.shortest x (hall x) (u ::ₘ v ::ₘ 0) (by simp [hu, hv]) (by simpa)
      have hpos : 1 ≤ (f x).card := by
        by_contra! hlt
        have hempty := Multiset.card_eq_zero.mp (show (f x).card = 0 by omega)
        apply hne
        rw [← h.value x (hall x), hempty]
        rfl
      exact Finset.mem_image.mpr ⟨f x, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, hpos, by simpa using htwo⟩,
        h.value x (hall x)⟩
  have hr := Finset.card_image_of_injOn hi
  rw [he] at hr
  exact congrArg (· + 1) hr.symm |>.trans (Finset.card_erase_add_one
    (show (0 : G) ∈ C+C by simpa using Finset.add_mem_add h0 h0))

end Counts

section Prime
variable {p : ℕ} [Fact p.Prime]

theorem Diagonal.prime_closure {D : Finset (ZMod p)} (h : Diagonal b D) (h0 : 0 ∈ D)
    (x : ZMod p) : x ∈ AddSubgroup.closure (D : Set (ZMod p)) := by
  obtain ⟨s, _, _, hm, y, hy, hne⟩ := h 0 h0
  have hy' : y ∈ AddSubgroup.closure (D : Set (ZMod p)) := AddSubgroup.subset_closure (hm y hy)
  have ht := (AddSubgroup.closure (D : Set (ZMod p))).nsmul_mem hy' (x / y).val
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ x hne] at ht
  exact ht

theorem Diagonal.prime_le_pow {A : Finset (ZMod p)} (h : Diagonal b A)
    (ha : A.Nonempty) (hb : 2 ≤ b) : p ≤ b ^ (A.card - 1) := by
  obtain ⟨D, hd, hm⟩ := h.minimal_subset ha
  obtain ⟨a, ha'⟩ := hm.1
  let C := D.image (· - a)
  have h0 : 0 ∈ C := Finset.mem_image.mpr ⟨a, ha', sub_self _⟩
  have hc := hm.translate a
  obtain ⟨f,hf⟩ := hc.canonical h0 hb
  let H := AddSubgroup.closure (C : Set (ZMod p))
  let emb : ZMod p → H := fun x => ⟨x, hc.2.1.prime_closure h0 x⟩
  have hi : Function.Injective emb := fun _ _ e => congrArg Subtype.val e
  have le := Nat.card_le_card_of_injective emb hi
  rw [Nat.card_zmod] at le
  exact le.trans ((hf.closure_card_le h0).trans (Nat.pow_le_pow_right (by omega)
    (Nat.sub_le_sub_right (Finset.card_image_le.trans <| Finset.card_le_card hd) 1)))

/-- The lower bound for s_b(p) in Theorem 8.1. -/
theorem Diagonal.logb_le_card {A : Finset (ZMod p)} (h : Diagonal b A)
    (ha : A.Nonempty) (hb : 2 ≤ b) :
    1 + Real.logb b p ≤ (A.card : ℝ) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlog := Real.logb_le_logb_of_le hb' hp'
    (show (p : ℝ) ≤ (b : ℝ) ^ ((A.card - 1 : ℕ) : ℝ) by
      rw [Real.rpow_natCast]
      exact_mod_cast h.prime_le_pow ha hb)
  rw [Real.logb_rpow (by linarith : (0 : ℝ) < b) hb'.ne',
    Nat.cast_sub (Finset.card_pos.mpr ha), Nat.cast_one] at hlog
  linarith

end Prime

end Green27
