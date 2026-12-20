import Green27.Basic
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.PiLex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Canonical expressions for sums

Choose a shortest multiset of summands. Among ties choose the lexicographically
largest count vector, prioritizing elements with short directed paths to zero.
Every submultiset is then canonical for its own sum.
-/

namespace Green27

variable {G : Type*} [AddCommGroup G]

/-- A replacement for the constant tuple with entries equal to x. -/
def Replacement (b : ℕ) (C : Finset G) (x : G) (u : Multiset G) : Prop :=
  u.card = b ∧ u.sum = b • x ∧ (∀ y ∈ u, y ∈ C) ∧ ∃ y ∈ u, y ≠ x

/-- The diagonal condition on the ordered b-term representation function. -/
def Diagonal (b : ℕ) (C : Finset G) : Prop :=
  ∀ x ∈ C, ∃ u, Replacement b C x u

/-- Inclusion minimality among nonempty sets satisfying the diagonal condition. -/
def MinimalDiagonal (b : ℕ) (C : Finset G) : Prop :=
  C.Nonempty ∧ Diagonal b C ∧ ∀ D ⊆ C, D.Nonempty → Diagonal b D → C.card ≤ D.card

theorem NoUniqueSums.diagonal {C : Finset G} (h : NoUniqueSums C) : Diagonal 2 C := by
  intro x hx
  obtain ⟨y, hy, z, hz, he, hd⟩ := h x hx x hx
  refine ⟨y ::ₘ z ::ₘ 0, ?_, ?_, ?_, ?_⟩
  · simp
  · simpa [two_nsmul] using he.symm
  · simp [hy, hz]
  · by_cases hxy : y = x
    · exact ⟨z, by simp, fun hzx => hd (.inl ⟨hxy.symm, hzx.symm⟩)⟩
    · exact ⟨y, by simp, hxy⟩

theorem Diagonal.minimal_subset {b : ℕ} {A : Finset G} (h : Diagonal b A) (ha : A.Nonempty) :
    ∃ C ⊆ A, MinimalDiagonal b C := by
  classical
  let sets := A.powerset.filter fun C => C.Nonempty ∧ Diagonal b C
  have ha' : A ∈ sets := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), ha, h⟩
  obtain ⟨C, hC, hm⟩ := sets.exists_min_image Finset.card ⟨A, ha'⟩
  obtain ⟨hsub, hn, hd⟩ := Finset.mem_filter.mp hC
  have hca := Finset.mem_powerset.mp hsub
  refine ⟨C, hca, hn, hd, ?_⟩
  intro D hD hDn hDd
  exact hm D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hD.trans hca), hDn, hDd⟩)

theorem Diagonal.translate [DecidableEq G] {b : ℕ} {C : Finset G}
    (h : Diagonal b C) (a : G) : Diagonal b (C.image (· - a)) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨u, hcard, hsum, hmem, y, hy, hne⟩ := h x hx
  refine ⟨u.map (· - a), by simpa, ?_, ?_, ?_⟩
  · rw [Multiset.sum_map_sub (f := fun x => x) (g := fun _ => a), Multiset.map_const',
      Multiset.sum_replicate, Multiset.map_id', hsum, hcard, nsmul_sub]
  · intro t ht
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp ht
    exact Finset.mem_image.mpr ⟨w, hmem w hw, rfl⟩
  · exact ⟨y - a, Multiset.mem_map.mpr ⟨y, hy, rfl⟩, sub_left_injective.ne hne⟩

theorem MinimalDiagonal.translate [DecidableEq G] {b : ℕ} {C : Finset G}
    (h : MinimalDiagonal b C) (a : G) : MinimalDiagonal b (C.image (· - a)) := by
  refine ⟨h.1.image _, h.2.1.translate a, ?_⟩
  intro D hD hDn hDd
  have hs : D.image (· - -a) ⊆ C := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hD hy)
    simpa using hx
  exact Finset.card_image_le.trans ((h.2.2 _ hs (hDn.image _)
    (hDd.translate (-a))).trans Finset.card_image_le)

namespace Canonical

variable {b : ℕ} {C : Finset G}

/-- A walk following one summand at each replacement. -/
private def Reaches (b : ℕ) (C : Finset G) : ℕ → G → Prop
  | 0, x => x = 0
  | n+1, x => ∃ u, Replacement b C x u ∧ ∃ y ∈ u, Reaches b C n y

private theorem reaches_zero (h : MinimalDiagonal b C) (h0 : 0 ∈ C) :
    ∀ x ∈ C, ∃ n, Reaches b C n x := by
  classical
  let D := C.filter fun x => ¬ ∃ n, Reaches b C n x
  have hd : D ⊆ C := Finset.filter_subset _ _
  have h0' : 0 ∉ D := fun hz => (Finset.mem_filter.mp hz).2 ⟨0, rfl⟩
  have hlt : D.card < C.card := Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hd).mpr ⟨0, h0, h0'⟩)
  intro x hx
  by_contra hbad
  apply hlt.not_ge
  refine h.2.2 D hd ⟨x, Finset.mem_filter.mpr ⟨hx, hbad⟩⟩ ?_
  intro y hy
  obtain ⟨hyC, hno⟩ := Finset.mem_filter.mp hy
  obtain ⟨u, hu⟩ := h.2.1 y hyC
  refine ⟨u, hu.1, hu.2.1, ?_, hu.2.2.2⟩
  intro z hz
  refine Finset.mem_filter.mpr ⟨hu.2.2.1 z hz, ?_⟩
  rintro ⟨n, hn⟩
  exact hno ⟨n + 1, u, hu, z, hz, hn⟩

private theorem distance (h : MinimalDiagonal b C) (h0 : 0 ∈ C) :
    ∃ d : G → ℕ, ∀ x ∈ C, x ≠ 0 →
      ∃ u, Replacement b C x u ∧ ∃ y ∈ u, d y < d x := by
  classical
  have reaches := reaches_zero h h0
  let d : G → ℕ := fun x => if hx : x ∈ C then Nat.find (reaches x hx) else 0
  have reach (x) (hx : x ∈ C) : Reaches b C (d x) x := by
    simp only [d, dite_eq_left hx]
    exact Nat.find_spec (reaches x hx)
  refine ⟨d, ?_⟩
  intro x hx hx0
  have hr := reach x hx
  cases he : d x with
  | zero =>
    rw [he] at hr
    exact (hx0 hr).elim
  | succ n =>
    rw [he] at hr
    obtain ⟨u, hu, y, hy, hr'⟩ := hr
    refine ⟨u, hu, y, hy, Nat.lt_succ_of_le ?_⟩
    have hyC := hu.2.2.1 y hy
    simp only [d, dite_eq_left hyC]
    exact Nat.find_min' (reaches y hyC) hr'

private theorem expressed [Finite G] (x : G) (hx : x ∈ AddSubgroup.closure (C : Set G)) :
    ∃ s : Multiset G, (∀ y ∈ s, y ∈ C) ∧ s.sum = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨{x}, by simpa, by simp⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨s, hs, rfl⟩ := ihx
    obtain ⟨t, ht, rfl⟩ := ihy
    exact ⟨s + t, fun z hz => (Multiset.mem_add.mp hz).elim (hs z) (ht z),
      Multiset.sum_add _ _⟩
  | neg x _ ih =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (addOrderOf_pos s.sum).ne'
    refine ⟨n • s, fun y hy => hs _ (Multiset.mem_nsmul.mp hy).2, ?_⟩
    have he := addOrderOf_nsmul_eq_zero s.sum
    rw [hn, succ_nsmul] at he
    rw [Multiset.sum_nsmul]
    exact (neg_eq_of_add_eq_zero_left he).symm

section Ordered

variable [Finite G] [LinearOrder G]

private def profile (s : Multiset G) : Lex (G → ℕ) := toLex (fun x => s.count x)

omit [AddCommGroup G] [Finite G] in
private theorem profile_add {u v : Multiset G} (z : Multiset G)
    (h : profile u < profile v) : profile (u + z) < profile (v + z) := by
  obtain ⟨x, hx, hl⟩ := h
  refine ⟨x, fun y hy => ?_, ?_⟩
  · change Multiset.count y _ = Multiset.count y _
    rw [Multiset.count_add, Multiset.count_add, show u.count y = v.count y from hx y hy]
  · change Multiset.count x _ < Multiset.count x _
    rw [Multiset.count_add, Multiset.count_add]
    exact Nat.add_lt_add_right hl _

private def Normal (C : Finset G) (s : Multiset G) : Prop :=
  (∀ y ∈ s, y ∈ C) ∧ ∀ u : Multiset G, (∀ y ∈ u, y ∈ C) → u.sum = s.sum →
    s.card ≤ u.card ∧ (u.card = s.card → profile u ≤ profile s)

private theorem exists_normal (x : G) (hx : x ∈ AddSubgroup.closure (C : Set G)) :
    ∃ s : Multiset G, Normal C s ∧ s.sum = x := by
  classical
  let _ := Fintype.ofFinite G
  have hex : ∃ n, ∃ s : Multiset G, s.card = n ∧ (∀ y ∈ s, y ∈ C) ∧ s.sum = x := by
    obtain ⟨s, hs⟩ := expressed x hx
    exact ⟨s.card, s, rfl, hs⟩
  let n := Nat.find hex
  let W := Finset.univ.filter fun s : Sym G n => (∀ y ∈ s.val, y ∈ C) ∧ s.val.sum = x
  have hw : ∀ s : Sym G n, s ∈ W ↔ (∀ y ∈ s.val, y ∈ C) ∧ s.val.sum = x := by
    intro s
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
  have hn : W.Nonempty := by
    obtain ⟨s, hcard, hs⟩ := Nat.find_spec hex
    exact ⟨⟨s, hcard⟩, (hw _).mpr hs⟩
  obtain ⟨s, hs, hm⟩ := W.exists_max_image (fun s => profile s.val) hn
  obtain ⟨hmem, hsum⟩ := (hw _).mp hs
  refine ⟨s.val, ⟨hmem, ?_⟩, hsum⟩
  intro u hu hue
  rw [s.property]
  exact ⟨Nat.find_min' hex ⟨u, rfl, hu, hue.trans hsum⟩,
    fun hcard => hm ⟨u, hcard⟩ ((hw _).mpr ⟨hu, hue.trans hsum⟩)⟩

omit [Finite G] in
private theorem Normal.unique {s u : Multiset G} (hs : Normal C s) (hu : Normal C u)
    (he : s.sum = u.sum) : s = u := by
  obtain ⟨hle, hl⟩ := hs.2 _ hu.1 he.symm
  obtain ⟨hge, hg⟩ := hu.2 _ hs.1 he
  have h := hle.antisymm hge
  have heq := (hg h).antisymm (hl h.symm)
  exact Multiset.ext.mpr (congrFun (toLex_inj.mp heq))

private theorem Normal.sub {s u : Multiset G} (hs : Normal C s) (hu : u ≤ s) :
    Normal C u := by
  refine ⟨fun x hx => hs.1 x (Multiset.mem_of_le hu hx), ?_⟩
  intro v hv he
  obtain ⟨z, rfl⟩ := Multiset.le_iff_exists_add.mp hu
  have hz : ∀ x ∈ v + z, x ∈ C := by
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (hv x)
      (fun h => hs.1 x (Multiset.mem_add.mpr (.inr h)))
  obtain ⟨hle, hl⟩ := hs.2 _ hz (by rw [Multiset.sum_add, Multiset.sum_add, he])
  rw [Multiset.card_add, Multiset.card_add] at hle
  refine ⟨Nat.le_of_add_le_add_right hle, fun hc => le_of_not_gt ?_⟩
  exact fun hp => (profile_add z hp).not_ge
    (hl (by rw [Multiset.card_add, Multiset.card_add, hc]))

omit [Finite G] in
private theorem Normal.zero_notMem {s : Multiset G} (hs : Normal C s) : 0 ∉ s := by
  intro h0
  have hle := hs.2 (s.erase 0)
    (fun y hy => hs.1 y (Multiset.mem_of_le (Multiset.erase_le _ _) hy))
    (by simpa using Multiset.sum_erase h0)
  exact (Multiset.card_erase_lt_of_mem h0).not_ge hle.1

private theorem Normal.count_lt (hb : 2 ≤ b)
    (ho : ∀ x ∈ C, x ≠ 0 → ∃ u, Replacement b C x u ∧ ∃ y ∈ u, y < x)
    {s : Multiset G} (hs : Normal C s) (x : G) : s.count x < b := by
  by_contra! hl
  have hx := Multiset.count_pos.mp ((by omega : 0 < b).trans_le hl)
  obtain ⟨u, hu, y, hy, hyx⟩ := ho x (hs.1 x hx) (fun h => hs.zero_notMem (h ▸ hx))
  have hn := hs.sub (Multiset.le_count_iff_replicate_le.mp hl)
  have hge := (hn.2 u hu.2.2.1 (hu.2.1.trans (Multiset.sum_replicate _ _).symm)).2
    (hu.1.trans (Multiset.card_replicate _ _).symm)
  have hy' := Multiset.mem_toFinset.mpr hy
  let z := u.toFinset.min' ⟨y, hy'⟩
  have hzx : z < x := (u.toFinset.min'_le y hy').trans_lt hyx
  apply hge.not_gt
  refine ⟨z, fun w hw => ?_, ?_⟩
  · have hwx := hw.trans hzx
    have hw0 : w ∉ u := fun hw' => hw.not_ge
      (u.toFinset.min'_le w (Multiset.mem_toFinset.mpr hw'))
    change (Multiset.replicate b x).count w = u.count w
    rw [Multiset.count_replicate, ite_eq_right hwx.ne', Multiset.count_eq_zero.mpr hw0]
  · change (Multiset.replicate b x).count z < u.count z
    rw [Multiset.count_replicate, ite_eq_right hzx.ne']
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (u.toFinset.min'_mem _))

end Ordered

end Canonical

/-- A choice of shortest representations closed under passing to submultisets. -/
structure CanonicalSystem (b : ℕ) (C : Finset G) (f : G → Multiset G) : Prop where
  supported : ∀ x ∈ AddSubgroup.closure (C : Set G), ∀ y ∈ f x, y ∈ C
  value : ∀ x ∈ AddSubgroup.closure (C : Set G), (f x).sum = x
  shortest : ∀ x ∈ AddSubgroup.closure (C : Set G), ∀ u : Multiset G,
    (∀ y ∈ u, y ∈ C) → u.sum = x → (f x).card ≤ u.card
  avoids_zero : ∀ x ∈ AddSubgroup.closure (C : Set G), 0 ∉ f x
  bounded : ∀ x ∈ AddSubgroup.closure (C : Set G), ∀ y, ¬ Multiset.replicate b y ≤ f x
  hereditary : ∀ x ∈ AddSubgroup.closure (C : Set G), ∀ u ≤ f x, f u.sum = u

open Canonical in
/-- Lemma 2.1. The order within each distance layer can be chosen arbitrarily. -/
theorem MinimalDiagonal.canonical [Finite G] {b : ℕ} {C : Finset G}
    (h : MinimalDiagonal b C) (h0 : 0 ∈ C) (hb : 2 ≤ b) :
    ∃ f : G → Multiset G, CanonicalSystem b C f := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨d, hd⟩ := distance h h0
  let r := Fintype.equivFin G
  let key := fun x : G => toLex (d x, r x)
  have hi : Function.Injective key :=
    fun _ _ he => r.injective (congrArg Prod.snd (toLex_inj.mp he))
  let _ : LinearOrder G := LinearOrder.lift' key hi
  have ho : ∀ x ∈ C, x ≠ 0 → ∃ u, Replacement b C x u ∧ ∃ y ∈ u, y < x := by
    intro x hx hne
    obtain ⟨u, hu, y, hy, hlt⟩ := hd x hx hne
    exact ⟨u, hu, y, hy, show key y < key x from Prod.Lex.lt_iff.mpr (.inl hlt)⟩
  let H := AddSubgroup.closure (C : Set G)
  let f : G → Multiset G := fun x =>
    if hx : x ∈ H then Classical.choose (exists_normal x hx) else 0
  have hf (x) (hx : x ∈ H) : Normal C (f x) ∧ (f x).sum = x := by
    simp only [f, dite_eq_left hx]
    exact Classical.choose_spec (exists_normal x hx)
  refine ⟨f, fun x hx => (hf x hx).1.1, fun x hx => (hf x hx).2, ?_, ?_, ?_, ?_⟩
  · intro x hx u hu he
    exact ((hf x hx).1.2 u hu (he.trans (hf x hx).2.symm)).1
  · exact fun x hx => (hf x hx).1.zero_notMem
  · intro x hx y hy
    exact ((hf x hx).1.count_lt hb ho y).not_ge (Multiset.le_count_iff_replicate_le.mpr hy)
  · intro x hx u hu
    have hn := (hf x hx).1.sub hu
    have hm : u.sum ∈ H := H.multiset_sum_mem u fun y hy => AddSubgroup.subset_closure
      (hn.1 y hy)
    exact (hf u.sum hm).1.unique hn (hf u.sum hm).2

theorem CanonicalSystem.count_lt [DecidableEq G] {b : ℕ} {C : Finset G} {f : G → Multiset G}
    (hs : CanonicalSystem b C f) {x : G} (hx : x ∈ AddSubgroup.closure (C : Set G)) (y : G) :
    (f x).count y < b :=
  lt_of_not_ge fun hy => hs.bounded x hx y (Multiset.le_count_iff_replicate_le.mp hy)

/-- A nonempty set with alternative diagonal representations contains a nonzero point. -/
theorem Diagonal.closure_ne_bot {b : ℕ} {C : Finset G} (h : Diagonal b C) (ha : 0 ∈ C) :
    AddSubgroup.closure (C : Set G) ≠ ⊥ := by
  obtain ⟨u, _, _, hm, y, hy, hne⟩ := h _ ha
  have hcl : y ∈ AddSubgroup.closure (C : Set G) := AddSubgroup.subset_closure (hm y hy)
  intro he
  rw [he] at hcl
  exact hne (AddSubgroup.mem_bot.mp hcl)

/-- Every element of a nonzero subgroup is a sum with distinct subsums,
after translating the original set by one of its elements. -/
theorem canonical_subsets [Finite G] [DecidableEq G] (A : Finset G)
    (hA : A.Nonempty) (h : NoUniqueSums A) :
    ∃ a ∈ A, ∃ H : AddSubgroup G, H ≠ ⊥ ∧
      ∀ x ∈ H, ∃ S : Finset G, S ⊆ A.image (fun y => y - a) ∧
        (∑ y ∈ S, y) = x ∧ ∀ U ⊆ S, ∀ V ⊆ S,
          (∑ y ∈ U, y) = (∑ y ∈ V, y) → U = V := by
  obtain ⟨C, hc, hmin⟩ := h.diagonal.minimal_subset hA
  obtain ⟨a, ha⟩ := hmin.1
  let D := C.image (· - a)
  have h0 : 0 ∈ D := Finset.mem_image.mpr ⟨a, ha, sub_self _⟩
  have hd := hmin.translate a
  obtain ⟨f, hf⟩ := hd.canonical h0 le_rfl
  refine ⟨a, hc ha, AddSubgroup.closure (D : Set G), hd.2.1.closure_ne_bot h0, ?_⟩
  intro x hx
  have hn : (f x).Nodup := Multiset.nodup_iff_count_le_one.mpr
    (fun y => Nat.le_of_lt_succ (hf.count_lt hx y))
  let S : Finset G := ⟨f x, hn⟩
  refine ⟨S, fun y hy => Finset.image_subset_image hc (hf.supported x hx y hy), ?_, ?_⟩
  · exact S.sum_val.symm.trans (hf.value x hx)
  intro U hu V hv he
  have he' : U.val.sum = V.val.sum := U.sum_val.trans (he.trans V.sum_val.symm)
  have hU := hf.hereditary x hx U.val (Finset.val_le_iff.mpr hu)
  have hV := hf.hereditary x hx V.val (Finset.val_le_iff.mpr hv)
  exact Finset.val_inj.mp (hU.symm.trans ((congrArg f he').trans hV))

end Green27
