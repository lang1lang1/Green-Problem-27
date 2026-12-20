import Green27.EliminationBounds
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped Pointwise

/-!
# Deferred substitution

A state keeps internal offsets and stored formulas in separate finite sets.
The index zero denotes an external formula. Index j+1 means a formula with
a single free representative at level j, omitted from the offset. All
alphabets include both signs and zero.
-/

namespace Green27.Elimination
open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

structure Alphabet (G : Type*) [AddCommGroup G] [DecidableEq G] where
  P : Finset G
  X : Finset G
  s : Finset ℕ
  F : ℕ → Finset G
  B : ℕ → Finset G
  hp : 0 ∈ P
  hx : 0 ∈ X
  hf : ∀ j ∈ s, 0 ∈ F j
  hb : ∀ j ∈ s, 0 ∈ B j

namespace Alphabet

variable (d : Alphabet G)

def sums (m x : ℕ) (n : ℕ → ℕ) :=
  m • d.P + x • d.X + ∑ j ∈ d.s, n j • (d.F j + d.B j)

variable {d} {m x p y : ℕ} {n f : ℕ → ℕ} {U V : Finset G}

lemma enlarge (h : U ⊆ d.sums m x n) (hm : m ≤ p) (hx : x ≤ y)
    (hf : ∀ j, n j ≤ f j) : U ⊆ d.sums p y f := by
  refine h.trans (add_subset_add (add_subset_add
    (nsmul_subset_nsmul (Subset.refl _) d.hp hm)
    (nsmul_subset_nsmul (Subset.refl _) d.hx hx)) ?_)
  have hz (j : ℕ) (hj : j ∈ d.s) : 0 ∈ d.F j + d.B j := by
    simpa using add_mem_add (d.hf j hj) (d.hb j hj)
  generalize d.s = s at hz ⊢
  induction s using Finset.induction_on with
  | empty => exact Subset.refl _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact add_subset_add (nsmul_subset_nsmul (Subset.refl _)
      (hz i (mem_insert_self _ _)) (hf i)) (ih fun j hj => hz j (mem_insert_of_mem hj))

lemma combine (h : U ⊆ d.sums m x n) (g : V ⊆ d.sums p y f) :
    U + V ⊆ d.sums (m+p) (x+y) (fun j => n j + f j) := by
  refine (add_subset_add h g).trans (le_of_eq ?_)
  unfold sums
  simp only [add_nsmul,sum_add_distrib]
  ac_rfl

lemma copies (h : U ⊆ d.sums m x n) (k : ℕ) :
    k • U ⊆ d.sums (m*k) (x*k) (fun j => n j*k) := by
  refine (nsmul_subset_nsmul_left h).trans (le_of_eq ?_)
  simp only [sums,mul_nsmul,nsmul_add,smul_sum]

lemma marks (d : Alphabet G) (k : ℕ) : k • d.P ⊆ d.sums k 0 (fun _ => 0) := by
  simp [sums]

end Alphabet

open Alphabet

structure State (G : Type*) where
  ordinary : Finset G
  stored : ℕ → Finset G

variable (P : Finset G) (Z : ℕ → Finset G)

/-- A merged offset uses an old offset and up to two edges. A newly
stored formula retains at most two frozen offsets. -/
def State.step (a : State G) (P : Finset G) (Z : ℕ → Finset G) : State G :=
  ⟨9 • a.ordinary + 4 • P,
   fun t => a.stored t ∪ (2 • Z t + 4 • a.ordinary + 2 • P)⟩

def State.run (a : State G) (P : Finset G) (Z : ℕ → Finset G) : ℕ → State G
  | 0 => a
  | k+1 => (a.run P Z k).step P Z

/-- All waiting roots are read at the same time. The target itself is
unchanged, so a member acquires just one stored offset. -/
def State.activate (a : State G) (j : ℕ) : State G :=
  ⟨a.ordinary + a.stored (j+1), a.stored⟩

def State.read (a : State G) (t : ℕ) := a.ordinary + a.stored t

def external (L t : ℕ) := if t = 0 then L else 0
def frozen (L t v : ℕ) := if t ≤ v+1 then L else 0

variable (d : Alphabet G)

/-- The formula at t = 0 has no representative. All other formulas
have no external terms and no offsets below the retained level. -/
def Frozen (Z : ℕ → Finset G) (m L : ℕ) : Prop :=
  ∀ t, Z t ⊆ d.sums m (external L t) (frozen L t)

/-- The cost of internal offsets is independent of all stored formulas.
The latter may additionally use two frozen labels. -/
structure Valid (Z : ℕ → Finset G) (a : State G) (m L : ℕ) (c : ℕ → ℕ) : Prop where
  pos : 1 ≤ m
  base : Frozen d Z m L
  offset : a.ordinary ⊆ d.sums m 0 c
  formula : ∀ t, a.stored t ⊆ d.sums m (external (2*L) t)
    (fun v => frozen (2*L) t v + c v)

variable {d Z} {a : State G} {m L : ℕ} {c : ℕ → ℕ}

lemma Frozen.enlarge_marks (h : Frozen d Z m L) {p : ℕ} (hp : m ≤ p) :
    Frozen d Z p L := fun t => enlarge (h t) hp le_rfl (fun _ => le_rfl)

lemma Valid.step (h : Valid d Z a m L c) :
    Valid d Z (a.step d.P Z) (13*m) L (fun v => c v*9) := by
  have := h.pos
  refine ⟨by omega,h.base.enlarge_marks (by omega),?_,?_⟩
  · exact enlarge (combine (copies h.offset 9) (marks d 4)) (by omega) (by decide)
      (fun v => by simp)
  · intro t
    apply union_subset
    · exact enlarge (h.formula t) (by omega) le_rfl (fun v => by omega)
    exact enlarge (combine (combine (copies (h.base t) 2) (copies h.offset 4)) (marks d 2))
      (by omega) (by unfold external; split <;> omega)
      (fun v => by unfold frozen; split <;> omega)

lemma Valid.run (h : Valid d Z a m L c) (k : ℕ) :
    Valid d Z (a.run d.P Z k) (13^k*m) L (fun v => c v * 9^k) := by
  induction k with
  | zero => simpa [State.run]
  | succ k ih =>
    rw [State.run, pow_succ' 13, mul_assoc, pow_succ]
    simp only [← mul_assoc]
    simpa only [mul_assoc] using ih.step

lemma Valid.activate (h : Valid d Z a m L c) (j : ℕ) :
    Valid d Z (a.activate j) (2*m) L (fun v => 2*c v + frozen (2*L) (j+1) v) := by
  refine ⟨by have := h.pos; omega,h.base.enlarge_marks (by omega),?_,?_⟩
  · exact enlarge (combine h.offset (h.formula (j+1))) (by omega)
      (by simp [external]) (fun v => by omega)
  · exact fun t => enlarge (h.formula t) (by omega) le_rfl (fun v => by omega)

def start (P : Finset G) (m : ℕ) (Z : ℕ → Finset G) : State G := ⟨m • P,Z⟩

lemma Frozen.start (h : Frozen d Z m L) (hm : 1 ≤ m) :
    Valid d Z (Elimination.start d.P m Z) m L (fun _ => 0) := by
  refine ⟨hm,h,marks d m,?_⟩
  intro t
  exact enlarge (h t) le_rfl (by unfold external; split <;> omega)
    (fun v => by unfold frozen; split <;> omega)

def phaseRun (P : Finset G) (Z : ℕ → Finset G) (m k : ℕ) :=
  ((start P m Z).run P Z k).read

/-- Only reading the formulas at the phase boundary doubles the
number of frozen terms. The number of rounds does not enter that count. -/
lemma Frozen.phase (h : Frozen d Z m L) (hm : 1 ≤ m) (k : ℕ) :
    Frozen d (phaseRun d.P Z m k) (2*(13^k*m)) (2*L) := by
  have hv := (h.start hm).run k
  intro t
  exact enlarge (combine hv.offset (hv.formula t)) (by omega) (by omega)
    (fun v => by simp)

def phases (P : Finset G) (Z : ℕ → Finset G) (m : ℕ) (k : ℕ → ℕ) :
    ℕ → (ℕ → Finset G) × ℕ
  | 0 => (Z,m)
  | i+1 =>
    let p := phases P Z m k i
    (phaseRun P p.1 p.2 (k i), 2*(13^(k i)*p.2))

lemma Frozen.phases (h : Frozen d Z m L) (hm : 1 ≤ m) (k : ℕ → ℕ) (i : ℕ) :
    let p := Elimination.phases d.P Z m k i
    1 ≤ p.2 ∧ Frozen d p.1 p.2 (2^i*L) := by
  induction i with
  | zero => simpa [Elimination.phases] using And.intro hm h
  | succ i ih =>
    obtain ⟨hp,hF⟩ := ih
    rw [Elimination.phases,pow_succ',mul_assoc]
    refine ⟨?_, hF.phase hp (k i)⟩
    have : 0 < (Elimination.phases d.P Z m k i).2 := hp
    change 0 < 2*(13^(k i)*(Elimination.phases d.P Z m k i).2)
    positivity

/-- The descending pass starts above its largest level, then activates
the next block of waiting formulas before running that level. -/
def descend (P : Finset G) (Z : ℕ → Finset G) (m : ℕ) (k : ℕ → ℕ) (j : ℕ) :
    ℕ → State G
  | 0 => start P m Z
  | i+1 => ((descend P Z m k (j+1) i).activate j).run P Z (k j)

def error (m : ℕ) (k : ℕ → ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => 13^(k j)*(2*error m k (j+1) i)

def count (L : ℕ) (k : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, v => (2*count L k (j+1) i v + frozen (2*L) (j+1) v)*9^(k j)

lemma Frozen.descend (h : Frozen d Z m L) (hm : 1 ≤ m) (k : ℕ → ℕ) (j i : ℕ) :
    Valid d Z (Elimination.descend d.P Z m k j i) (error m k j i) L (count L k j i) := by
  induction i generalizing j with
  | zero => simpa [Elimination.descend,error,show count L k j 0 = fun _ => 0 by rfl]
      using h.start hm
  | succ i ih => exact ((ih (j+1)).activate j).run (k j)



theorem count_bound (k : ℕ → ℕ) (R : ℕ) (hk : ∀ j, k j ≤ R) (j i v : ℕ) :
    count L k j i v + 2*L ≤ (2*9^R)^(v+1-j)*(2*L) := by
  induction i generalizing j with
  | zero =>
    rw [count,zero_add]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  | succ i ih =>
    have hprev := ih (j+1)
    rw [count]
    by_cases he : j ≤ v
    · rw [frozen,ite_eq_left (by omega : j+1 ≤ v+1), show v+1-j = v+1-(j+1)+1 by omega,
        pow_succ',mul_assoc]
      let c := count L k (j+1) i v
      have h₁ := Nat.mul_le_mul_left (2*c+2*L) (Nat.pow_le_pow_right (by decide : 0 < 9) (hk j))
      have h₂ := Nat.le_mul_of_pos_right (2*L) (by positivity : 0 < 9^R)
      refine le_trans ?_ (Nat.mul_le_mul_left _ hprev)
      change (2*c+2*L)*9^(k j)+2*L ≤ 2*9^R*(c+2*L)
      exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)
    · rw [show v+1-(j+1) = 0 by omega,pow_zero,one_mul] at hprev
      rw [show count L k (j+1) i v = 0 by omega, frozen,ite_eq_right (by omega : ¬ j+1 ≤ v+1),
        show v+1-j = 0 by omega]
      simp

def finalCount (L : ℕ) (k : ℕ → ℕ) (i v : ℕ) := 2 * count L k 0 i v + 2*L

lemma finalCount_le (k : ℕ → ℕ) (C : ℝ) (hk : ∀ j, k j ≤ roundsPerLevel C) (i v : ℕ) :
    finalCount L k i v ≤ 4*L * 2^beta C * (2^v)^beta C := by
  have h := count_bound (L:=L) k _ hk 0 i v
  have hF : 2*9^roundsPerLevel C ≤ 2 ^ beta C := by
    unfold beta
    rw [pow_add,pow_mul,pow_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 9 ≤ 2^4) _)
  have h' := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hF _))
  rw [Nat.sub_zero,pow_succ, ← pow_mul, Nat.mul_comm (beta C) v,pow_mul] at h'
  unfold finalCount
  exact (le_trans (by omega) (Nat.mul_le_mul_left 2 h')).trans_eq (by ring)

lemma finalCount_power (k : ℕ → ℕ) (C : ℝ) (hk : ∀ j, k j ≤ roundsPerLevel C)
    (i v l : ℕ) (hv : 1 ≤ v) (hl : L ≤ 2^l) :
    finalCount L k i v ≤ (2^v)^(l+2+2*beta C) := by
  refine (finalCount_le k C hk i v).trans ?_
  have h2 : 2 ≤ 2^v := Nat.pow_le_pow_right (n:=2) (by decide) hv
  rw [show l+2+2*beta C = l+2+beta C+beta C by omega,pow_add (_^v)]
  refine Nat.mul_le_mul_right _ ?_
  refine le_trans ?_ (Nat.pow_le_pow_left h2 _)
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul_right _ (by rw [mul_comm]; exact Nat.mul_le_mul_right 4 hl)

def represented (Q : Finset G) (a : State G) := Q + a.read 0

/-- Reading a permanent formula contributes its stored expression
once. A representative from Q is the only term outside the alphabets. -/
lemma Valid.read (h : Valid d Z a m L c) (Q : Finset G) :
    represented Q a ⊆ Q + (2*m) • d.P + (2*L) • d.X +
      ∑ v ∈ d.s, (2*c v + 2*L) • (d.F v + d.B v) := by
  rw [add_assoc Q,add_assoc Q]
  refine add_subset_add (Subset.refl _) ?_
  exact enlarge (combine h.offset (h.formula 0)) (by omega)
    (by simp [external]) (fun v => by simp [frozen]; omega)



def finalState (d : Alphabet G) (Z : ℕ → Finset G) (m : ℕ) (p k : ℕ → ℕ) (i : ℕ) :=
  let r := phases d.P Z m p 6
  descend d.P r.1 r.2 k 0 i

def finalMarks (d : Alphabet G) (Z : ℕ → Finset G) (m : ℕ) (p k : ℕ → ℕ) (i : ℕ) :=
  (2*error (phases d.P Z m p 6).2 k 0 i) • d.P

/-- The error and occurrence bounds for six phases and the full
descending schedule. The number of terms from X is independent of
both schedules. Unused levels have zero rounds. -/
theorem forms {A Q : Finset G} (h : Frozen d Z m L) (hm : 1 ≤ m)
    (p k : ℕ → ℕ) (i l : ℕ) (C : ℝ) (hl : L ≤ 2^l) (hs : ∀ j ∈ d.s, 1 ≤ j)
    (hk : ∀ j, k j ≤ roundsPerLevel C)
    (hr : A ⊆ represented Q (finalState d Z m p k i)) :
    ∃ n : ℕ → ℕ, (∀ j ∈ d.s, n j ≤ (2^j)^(l+8+2*beta C)) ∧
      A ⊆ Q + finalMarks d Z m p k i + (128*L) • d.X +
        ∑ j ∈ d.s, n j • (d.F j + d.B j) := by
  obtain ⟨hp,hF⟩ := h.phases hm p 6
  have hv := hF.descend hp k 0 i
  refine ⟨finalCount (2^6*L) k i,?_,?_⟩
  · intro j hj
    have hL : 2^6*L ≤ 2^(l+6) := by
      rw [pow_add,mul_comm]
      exact Nat.mul_le_mul_right _ hl
    exact finalCount_power k C hk i j (l+6) (hs j hj) hL
  · rw [show 128*L = 2*(2^6*L) by ring]
    exact hr.trans (hv.read Q)

end Green27.Elimination
