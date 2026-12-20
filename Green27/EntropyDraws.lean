import Green27.EntropySlots
import Green27.Frequency

/-! Uniform independent digits for successive choices of eligible partners. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy
namespace Draw

variable {B V : Type*} {h n : ℕ}

/-- The base point fixes the input list and any separate random choices. -/
abbrev Sample (B : Type*) (n h : ℕ) := B × (Fin n → Fin h)

def Adapted (U : ℕ → Sample B n h → V) : Prop :=
  ∀ (i : Fin n) (ω ω' : Sample B n h), ω.1 = ω'.1 →
    (∀ j : Fin n, j.val < i.val → ω.2 j = ω'.2 j) →
    (U i.val ω = U i.val ω' ↔ ω.2 i = ω'.2 i)

def replace (i : Fin n) (ω : Sample B n h) (a : Fin h) : Sample B n h :=
  (ω.1,Function.update ω.2 i a)

lemma unchanged (i j : Fin n) (ω : Sample B n h) (a : Fin h) (hne : j ≠ i) :
    (replace i ω a).2 j = ω.2 j :=
  Function.update_of_ne hne _ _

variable [DecidableEq V] [Fintype B] [Nonempty B] [NeZero h]

/-- On every event determined by the base point, a fresh digit gives the
same one-step bound after fixing any earlier subword. -/
theorem sequential {U : ℕ → Sample B n h → V} (hu : Adapted U)
    (E : Finset (Sample B n h)) (he : ∀ ω ∈ E, ∀ ω', ω.1 = ω'.1 → ω' ∈ E) :
    Sequential (Walk.Law.flat _) E U n (1/h) := by
  intro k hk S hs ω₀
  let i : Fin n := ⟨k,hk⟩
  let X := cylinder E U (insert k S) ω₀
  let Y := cylinder E U S ω₀
  let f (t : Sample B n h × Fin h) := replace i t.1 t.2
  have mem (ω : Sample B n h) (hω : ω ∈ X) (a : Fin h) : replace i ω a ∈ Y := by
    obtain ⟨hm,hv⟩ := mem_filter.mp hω
    refine mem_filter.mpr ⟨he ω hm _ rfl,fun j hj => ?_⟩
    have hjk := mem_range.mp (hs hj)
    let j' : Fin n := ⟨j,lt_trans hjk hk⟩
    have eq (l : Fin n) (hl : l.val < k) : (replace i ω a).2 l = ω.2 l :=
      unchanged i l ω a (by intro e; exact ne_of_lt hl (congrArg Fin.val e))
    exact ((hu j' (replace i ω a) ω rfl (fun l hl => eq l (lt_trans hl hjk))).mpr
      (eq j' hjk)).trans (hv j (mem_insert_of_mem hj))
  have inj : Set.InjOn f ↑(X ×ˢ (univ : Finset (Fin h))) := by
    rintro ⟨ω,a⟩ hω ⟨ω',a'⟩ hω' eq
    change replace i ω a = replace i ω' a' at eq
    have hbase : ω.1 = ω'.1 := (Prod.mk.inj eq).1
    have e (l : Fin n) (hl : l ≠ i) : ω.2 l = ω'.2 l := by
      rw [← unchanged i l ω a hl,eq,unchanged i l ω' a' hl]
    have h₁ : U k ω = U k ω₀ :=
      (mem_filter.mp (mem_product.mp hω).1).2 k (mem_insert_self _ _)
    have h₂ : U k ω' = U k ω₀ :=
      (mem_filter.mp (mem_product.mp hω').1).2 k (mem_insert_self _ _)
    have hi := (hu i ω ω' hbase (fun l hl => e l
      (by intro heq; exact ne_of_lt hl (congrArg Fin.val heq)))).mp (h₁.trans h₂.symm)
    refine Prod.ext (Prod.ext hbase (funext fun l => ?_)) ?_
    · by_cases hl : l = i
      · exact hl ▸ hi
      · exact e l hl
    · simpa [replace] using congrFun (congrArg Prod.snd eq) i
  have hcard : (X ×ˢ (univ : Finset (Fin h))).card ≤ Y.card :=
    card_le_card_of_injOn f (fun t ht => mem t.1 (mem_product.mp ht).1 t.2) inj
  rw [card_product,card_univ,Fintype.card_fin] at hcard
  have hh : 0 < (h : ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  have hc : (X.card : ℝ) ≤ 1/h * Y.card := by
    rw [one_div,inv_mul_eq_div]
    exact (le_div_iff₀ hh).mpr (by exact_mod_cast hcard)
  simp only [Walk.Law.flat,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

section Stream

omit [DecidableEq V] [Fintype B] [Nonempty B] [NeZero h]

variable (input : B → ℕ → V) (pick : V → V → Fin h ↪ V)

/-- Each next choice is made from the partners common to the new
input and the preceding partner. -/
def path (n : ℕ) (ω : Sample B (n+1) h) : ℕ → V
  | 0 => pick (input ω.1 0) (input ω.1 0) (ω.2 0)
  | i+1 =>
    let v := path n ω i
    if hi : i < n then pick (input ω.1 (i+1)) v (ω.2 ⟨i+1,by omega⟩) else v

lemma path_adapted : Adapted (n := n+1) (fun i ω => path input pick n ω i) := by
  intro i ω ω' hb
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero =>
    intro _
    simp only [path,hb]
    exact (pick _ _).injective.eq_iff
  | succ i ih =>
    intro eq
    have hprev : path input pick n ω i = path input pick n ω' i :=
      (ih (by omega) (fun j hj => eq j (Nat.lt_succ_of_lt hj))).mpr
        (eq ⟨i,by omega⟩ (Nat.lt_succ_self _))
    simp only [path,hb,hprev,dite_eq_left (show i < n by omega)]
    exact (pick _ _).injective.eq_iff

lemma path_mem {E : V → V → Prop} (hp : ∀ a b j, E a (pick a b j) ∧ E b (pick a b j))
    (ω : Sample B (n+1) h) (i : ℕ) (hi : i ≤ n) :
    E (input ω.1 i) (path input pick n ω i) := by
  cases i with
  | zero => exact (hp _ _ _).1
  | succ i =>
    rw [path]
    simp only [dite_eq_left (show i < n by omega)]
    exact (hp _ _ _).1

lemma path_step {E : V → V → Prop} (hp : ∀ a b j, E a (pick a b j) ∧ E b (pick a b j))
    (ω : Sample B (n+1) h) (i : Fin n) :
    E (path input pick n ω i.val) (path input pick n ω (i.val+1)) := by
  rw [path]
  simp only [dite_eq_left i.isLt]
  exact (hp _ _ _).2

end Stream

omit [DecidableEq V] [NeZero h] in
/-- Exactly h options may be retained in every intersection. -/
theorem common [Fintype V] (E : V → V → Prop)
    (hc : ∀ a b, h ≤ ((univ : Finset V).filter fun v => E a v ∧ E b v).card) :
    ∃ pick : V → V → Fin h ↪ V, ∀ a b j, E a (pick a b j) ∧ E b (pick a b j) := by
  have each (a b : V) : ∃ f : Fin h ↪ V, ∀ j, E a (f j) ∧ E b (f j) := by
    let S := (univ : Finset V).filter fun v => E a v ∧ E b v
    have hs : Fintype.card (Fin h) ≤ Fintype.card S := by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact hc a b
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
    exact ⟨e.trans (Function.Embedding.subtype _),fun j => (mem_filter.mp (e j).property).2⟩
  choose f hf using each
  exact ⟨f,hf⟩

end Draw

end Green27.Entropy
