import Green27.Deferred

/-!
# Local rules for the deferred elimination trace

For a label y, write x for the representative of its ordinary block and
q for its free target. The internal offset y-x and the stored formula x-q
are never substituted for one another within a round.
-/

namespace Green27.Elimination
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

structure Frame (G : Type*) where
  x : G → G
  q : G → G
  tag : G → ℕ

def Frame.off (a : Frame G) (y : G) := y - a.x y
def Frame.row (a : Frame G) (y : G) := a.x y - a.q y

/-- Both signs of each offset are allowed, as are zero coefficients. -/
def values (A : Finset G) (f : G → G) :=
  insert 0 (A.image f ∪ -(A.image f))

def Frame.state (a : Frame G) (A : Finset G) : State G :=
  ⟨values A a.off, fun t => values (A.filter fun y => t ≤ a.tag y) a.row⟩

variable {A P Q : Finset G} {a b : Frame G} {Z : ℕ → Finset G} {s : State G}

def Refines (r s : State G) : Prop :=
  r.ordinary ⊆ s.ordinary ∧ ∀ t, r.stored t ⊆ s.stored t

lemma of_values {f : G → G} {S : Finset G} (hz : 0 ∈ S)
    (h : ∀ y ∈ A, f y ∈ S ∧ -f y ∈ S) : values A f ⊆ S := by
  intro z he
  rcases mem_insert.mp he with rfl | he
  · exact hz
  rcases mem_union.mp he with hp | hn
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact (h y hy).1
  · obtain ⟨z,hz,rfl⟩ := mem_neg.mp hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (h y hy).2

lemma in_values (f : G → G) {y : G} (hy : y ∈ A) :
    f y ∈ values A f ∧ -f y ∈ values A f := by
  have h := mem_image_of_mem f hy
  exact ⟨mem_insert_of_mem (mem_union_left _ h),
    mem_insert_of_mem (mem_union_right _ (neg_mem_neg h))⟩

lemma Frame.pad (a : Frame G) (A : Finset G) :
    0 ∈ (a.state A).ordinary ∧ ∀ t, 0 ∈ (a.state A).stored t :=
  ⟨mem_insert_self _ _,fun _ => mem_insert_self _ _⟩

/-- The change of representative uses at most two edges. Stored
formulas may be inherited from the receiving root, or obtained from
two frozen labels, four internal offsets and two marks. -/
structure Update (A P : Finset G) (Z : ℕ → Finset G) (a b : Frame G) : Prop where
  edge : ∀ y ∈ A, let D := 8 • (a.state A).ordinary + 4 • P
    a.x y - b.x y ∈ D ∧ b.x y - a.x y ∈ D
  formula : ∀ y ∈ A, ∀ t ≤ b.tag y,
    let D := (a.state A).stored t ∪ (2 • Z t + 4 • (a.state A).ordinary + 2 • P)
    b.row y ∈ D ∧ -b.row y ∈ D

lemma Update.refines (h : Update A P Z a b) (hp : 0 ∈ P)
    (hu : Refines (a.state A) s) {W : ℕ → Finset G} (hw : ∀ t, Z t ⊆ W t) :
    Refines (b.state A) (s.step P W) := by
  have h0 := hu.1 (a.pad A).1
  constructor
  · change values A b.off ⊆ 9 • s.ordinary + 4 • P
    rw [show (9:ℕ) = 1+8 by decide,add_nsmul,one_nsmul,add_assoc]
    apply of_values (by simpa using add_mem_add h0 (add_mem_add
      (zero_mem_nsmul (n:=8) h0) (zero_mem_nsmul (n:=4) hp)))
    intro y hy
    have hi := in_values a.off hy
    have hu' := add_subset_add (nsmul_subset_nsmul_left (n:=8) hu.1)
      (Subset.refl (4 • P))
    constructor
    · rw [show b.off y = a.off y + (a.x y - b.x y) by unfold Frame.off; abel]
      exact add_mem_add (hu.1 hi.1) (hu' (h.edge y hy).1)
    · rw [show -b.off y = -a.off y + (b.x y - a.x y) by unfold Frame.off; abel]
      exact add_mem_add (hu.1 hi.2) (hu' (h.edge y hy).2)
  · intro t
    have hs : ((a.state A).step P Z).stored t ⊆ (s.step P W).stored t :=
      union_subset_union (hu.2 t) (add_subset_add (add_subset_add
        (nsmul_subset_nsmul_left (hw t)) (nsmul_subset_nsmul_left hu.1)) (Subset.refl _))
    refine of_values (mem_union_left _ (hu.2 t ((a.pad A).2 t))) ?_
    intro y hy
    have hr := h.formula y (mem_filter.mp hy).1 t (mem_filter.mp hy).2
    exact ⟨hs hr.1,hs hr.2⟩

inductive Rounds (A P : Finset G) (Z : ℕ → Finset G) (a : Frame G) : ℕ → Frame G → Prop
  | nil : Rounds A P Z a 0 a
  | step {k b c} : Rounds A P Z a k b → Update A P Z b c → Rounds A P Z a (k+1) c

lemma Rounds.refines {k : ℕ} (h : Rounds A P Z a k b) (hp : 0 ∈ P)
    (hu : Refines (a.state A) s) {W : ℕ → Finset G} (hw : ∀ t, Z t ⊆ W t) :
    Refines (b.state A) (s.run P W k) := by
  induction h with
  | nil => exact hu
  | step _ hu ih => exact hu.refines hp ih hw

/-- When a waiting formula is activated the new representative is
its target. At a phase boundary a label which freezes can instead
represent itself, so the whole offset passes into the stored row. -/
structure Activate (A : Finset G) (a b : Frame G) (j : ℕ) : Prop where
  shift : ∀ y ∈ A, b.x y = a.x y ∨ (j+1 ≤ a.tag y ∧ b.x y = a.q y)
  keep : ∀ y ∈ A, b.row y = 0 ∨ (b.tag y ≤ a.tag y ∧ b.row y = a.row y)

lemma Activate.refines {j : ℕ} (h : Activate A a b j) (hu : Refines (a.state A) s) :
    Refines (b.state A) (s.activate j) := by
  have h0 := hu.1 (a.pad A).1
  have ht (t : ℕ) := hu.2 t ((a.pad A).2 t)
  constructor
  · refine of_values (by simpa [State.activate] using add_mem_add h0 (ht (j+1))) ?_
    intro y hy
    have hi := in_values a.off hy
    rcases h.shift y hy with he | ⟨hj,he⟩
    · rw [show b.off y = a.off y by simp [Frame.off,he]]
      exact ⟨by simpa [State.activate] using add_mem_add (hu.1 hi.1) (ht (j+1)),
        by simpa [State.activate] using add_mem_add (hu.1 hi.2) (ht (j+1))⟩
    · have hr := in_values (A:=A.filter fun z => j+1 ≤ a.tag z) a.row (mem_filter.mpr ⟨hy,hj⟩)
      rw [show b.off y = a.off y + a.row y by unfold Frame.off Frame.row; rw [he]; abel,
        neg_add]
      exact ⟨add_mem_add (hu.1 hi.1) (hu.2 _ hr.1),add_mem_add (hu.1 hi.2) (hu.2 _ hr.2)⟩
  · intro t
    refine of_values (ht t) ?_
    intro y hy
    obtain ⟨hy,hj⟩ := mem_filter.mp hy
    rcases h.keep y hy with he | ⟨hle,he⟩
    · rw [he,neg_zero]; exact ⟨ht t,ht t⟩
    rw [he]
    have hr := in_values (A:=A.filter fun z => t ≤ a.tag z) a.row (mem_filter.mpr ⟨hy,hj.trans hle⟩)
    exact ⟨hu.2 t hr.1,hu.2 t hr.2⟩



/-- At a phase boundary a member may become frozen, passing its
entire offset to its stored expression. -/
structure Freeze (A : Finset G) (a b : Frame G) : Prop where
  unchanged : ∀ y ∈ A, b.x y = a.x y ∨ b.x y = y
  replace : ∀ y ∈ A, b.row y = 0 ∨
    (b.tag y ≤ a.tag y ∧ (b.row y = a.row y ∨ b.row y = a.off y + a.row y))

lemma Freeze.read (h : Freeze A a b) (hu : Refines (a.state A) s) (t : ℕ) :
    (b.state A).stored t ⊆ s.read t := by
  have h0 := hu.1 (a.pad A).1
  have ht := hu.2 t ((a.pad A).2 t)
  have hz : 0 ∈ s.read t := by simpa [State.read] using add_mem_add h0 ht
  refine of_values hz ?_
  intro y hy
  obtain ⟨hy,hj⟩ := mem_filter.mp hy
  rcases h.replace y hy with he | ⟨hle,he⟩
  · rw [he,neg_zero]; exact ⟨hz,hz⟩
  have hr := in_values (A:=A.filter fun z => t ≤ a.tag z) a.row (mem_filter.mpr ⟨hy,hj.trans hle⟩)
  rcases he with he | he
  · rw [he]
    exact ⟨by simpa [State.read] using add_mem_add h0 (hu.2 t hr.1),
      by simpa [State.read] using add_mem_add h0 (hu.2 t hr.2)⟩
  have hi := in_values a.off hy
  rw [he,neg_add]
  exact ⟨add_mem_add (hu.1 hi.1) (hu.2 t hr.1),add_mem_add (hu.1 hi.2) (hu.2 t hr.2)⟩

lemma Freeze.off (h : Freeze A a b) (hu : Refines (a.state A) s) :
    (b.state A).ordinary ⊆ s.ordinary := by
  have hz := hu.1 (a.pad A).1
  refine of_values hz ?_
  intro y hy
  rcases h.unchanged y hy with he | he
  · have hi := in_values a.off hy
    rw [show b.off y = a.off y by simp [Frame.off,he]]
    exact ⟨hu.1 hi.1,hu.1 hi.2⟩
  rw [show b.off y = 0 by simp [Frame.off,he],neg_zero]
  exact ⟨hz,hz⟩

inductive Phases (A P : Finset G) (a : Frame G) (p : ℕ → ℕ) : ℕ → Frame G → Prop
  | nil : Phases A P a p 0 a
  | step {i b c e} : Phases A P a p i b →
      Rounds A P (b.state A).stored b (p i) c → Freeze A c e → Phases A P a p (i+1) e

lemma phase_offsets (hp : 0 ∈ P) (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    ((start P m Z).run P Z k).ordinary ⊆ (13^k*m) • P := by
  induction k with
  | zero => simp [State.run,start]
  | succ k ih =>
    have ht := add_subset_add (nsmul_subset_nsmul_left (n:=9) ih) (Subset.refl (4 • P))
    rw [← mul_nsmul,← add_nsmul] at ht
    have hm' : 1 ≤ 13^k*m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ',mul_assoc]
    exact ht.trans (nsmul_subset_nsmul (Subset.refl P) hp (by omega))

lemma Phases.refines {p : ℕ → ℕ} {i m : ℕ} (h : Phases A P a p i b) (hp : 0 ∈ P)
    (hm : 1 ≤ m) (hu : Refines (a.state A) (start P m Z)) :
    let r := phases P Z m p i
    1 ≤ r.2 ∧ Refines (b.state A) (start P r.2 r.1) := by
  induction h with
  | nil => exact ⟨hm,hu⟩
  | @step i b c e _ hr hf ih =>
    obtain ⟨hpos,hb⟩ := ih
    have hg := hr.refines hp hb (W:=(phases P Z m p i).1) hb.2
    have ho := (hf.off hg).trans (phase_offsets hp _ hpos (p i))
    let u := 13^(p i)*(phases P Z m p i).2
    have hpos' : 0 < u := by
      have : 0 < (phases P Z m p i).2 := hpos
      unfold u
      positivity
    exact ⟨show 1 ≤ 2*u by omega,
      ho.trans (nsmul_subset_nsmul (Subset.refl P) hp (show u ≤ 2*u by omega)),hf.read hg⟩

inductive Levels (A P : Finset G) (a : Frame G) (k : ℕ → ℕ) : ℕ → ℕ → Frame G → Prop
  | nil (j) : Levels A P a k j 0 a
  | step {i j b c e} : Levels A P a k (j+1) i b → Activate A b c j →
      Rounds A P (a.state A).stored c (k j) e → Levels A P a k j (i+1) e

lemma Levels.refines {k : ℕ → ℕ} {j i m : ℕ} (h : Levels A P a k j i b) (hp : 0 ∈ P)
    (hu : Refines (a.state A) (start P m Z)) :
    Refines (b.state A) (descend P Z m k j i) := by
  induction h with
  | nil => exact hu
  | step _ hf hr ih => exact hr.refines hp (hf.refines ih) hu.2

lemma Frame.read (hu : Refines (a.state A) s) (he : ∀ y ∈ A, a.q y ∈ Q) :
    A ⊆ represented Q s := by
  intro y hy
  have hi := in_values a.off hy
  have hj := in_values (A:=A.filter fun z => 0 ≤ a.tag z) a.row
    (mem_filter.mpr ⟨hy,Nat.zero_le _⟩)
  have h := add_mem_add (he y hy) (add_mem_add (hu.1 hi.1) (hu.2 0 hj.1))
  rw [show a.q y + (a.off y + a.row y) = y by unfold Frame.off Frame.row; abel] at h
  exact h



/-- The final representation follows from the local updates on
original labels and the numerical schedule at each level. -/
theorem trace_forms {d : Alphabet G} {m L l i : ℕ} {c : Frame G} {p k : ℕ → ℕ}
    {M D C : ℝ} {u z : ℕ → ℕ → ℕ}
    (h : Frozen d (a.state A).stored m L) (hm : 1 ≤ m) (hl : L ≤ 2^l)
    (ho : (a.state A).ordinary ⊆ m • d.P)
    (hs : ∀ j ∈ d.s, 1 ≤ j) (hD : 0 < D) (hC : 1 ≤ C)
    (hr : ∀ j, Schedule M (cutoff D j) (u j) (z j) (k j))
    (hu : ∀ j, (u j 0:ℝ) ≤ C*cutoff D j)
    (hp : Phases A d.P a p 6 b) (hd : Levels A d.P b k 0 i c)
    (he : ∀ y ∈ A, c.q y ∈ Q) :
    ∃ n : ℕ → ℕ, (∀ j ∈ d.s, n j ≤ (2^j)^(l+8+2*beta C)) ∧
      A ⊆ Q + finalMarks d (a.state A).stored m p k i + (128*L) • d.X +
        ∑ j ∈ d.s, n j • (d.F j + d.B j) := by
  have hk (j : ℕ) := (hr j).level_rounds (by unfold cutoff; positivity) hC (hu j)
  have hinit : Refines (a.state A) (start d.P m (a.state A).stored) :=
    ⟨ho,fun _ => Subset.refl _⟩
  have hb := (hp.refines d.hp hm hinit).2
  exact forms h hm p k i l C hl hs hk (Frame.read (hd.refines d.hp hb) he)

end Green27.Elimination
