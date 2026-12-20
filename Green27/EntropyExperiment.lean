import Green27.EntropyNoise

/-! The finite partner experiment on dense eligible rows. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Green27.Entropy
namespace Draw
open Path

variable {B V G L : Type*} {n h : ℕ} {E : V → V → Prop}

abbrev Edge (E : V → V → Prop) := {p : V × V // E p.1 p.2}

def first (e : Edge E) := e.val.1
def last (e : Edge E) := e.val.2

variable (input : B → ℕ → V) (pick : V → V → Fin h ↪ V)

def steps (n : ℕ) (hp : ∀ a b j, E a (pick a b j) ∧ E b (pick a b j))
    (i : Fin n) (ω : Sample B (n+1) h) : Edge E :=
  ⟨(_, _), path_step input pick hp ω i⟩

lemma follows (hp : ∀ a b j, E a (pick a b j) ∧ E b (pick a b j)) :
    Follows first last (steps input pick n hp) (fun ω => path input pick n ω 0) := by
  intro i ω
  unfold first steps
  split
  · next he => simp [he]
  · next he => exact congrArg (path input pick n ω) (Nat.sub_add_cancel (show 1 ≤ i.val by omega)).symm

lemma vertex_path (hp : ∀ a b j, E a (pick a b j) ∧ E b (pick a b j)) (m : ℕ)
    (ω : Sample B (n+1) h) :
    vertex last (steps input pick n hp) (fun w => path input pick n w 0) ω m =
      path input pick n ω m ∨ n < m := by
  unfold vertex
  split
  · next hm => left; exact congrArg (path input pick n ω) (Nat.sub_add_cancel hm.1)
  · next hm =>
    by_cases hzero : m = 0
    · left; rw [hzero]
    · right; omega

lemma drop_noise {C : Type*} (ω : Sample (C × B) (n+1) h) (m : ℕ) :
    path (fun b : C × B => input b.2) pick n ω m = path input pick n (ω.1.2,ω.2) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [path,ih]

variable [DecidableEq V] [Fintype B] [Nonempty B] [NeZero h] [Fintype V]
  [Fintype L] [DecidableEq L] [AddCommGroup G] [DecidableEq G]

omit [Fintype V] in
lemma path_sequential (hp : ∀ a b j, E a (pick a b j) ∧ E b (pick a b j)) :
    Sequential (Walk.Law.flat _) univ (fun m ω => vertex last (steps input pick n hp)
      (fun w => path input pick n w 0) ω m) (n+1) (1/h) := by
  apply sequential _ _ (by intros; exact mem_univ _)
  intro i ω ω' hb he
  dsimp only
  rw [(vertex_path input pick hp i.val ω).resolve_right (by omega),
    (vertex_path input pick hp i.val ω').resolve_right (by omega)]
  exact path_adapted input pick i ω ω' hb he

def sumPath (x : V → G) (ω : Sample B (n+1) h) : G :=
  ∑ i : Fin (n+1), x (path input pick n ω i.val)

omit [Fintype V] [DecidableEq V] [Fintype B] [Nonempty B] [NeZero h] [DecidableEq G] in
lemma sum_path (x : V → G) (hp : ∀ a b j, E a (pick a b j) ∧ E b (pick a b j)) :
    partnerSum x last (steps input pick n hp) (fun w => path input pick n w 0) =
      sumPath input pick x := by
  ext ω
  unfold partnerSum sumPath
  rw [Fin.sum_univ_succ]
  rfl

/-- The entropy of the sum of the actual partners, after removing the
two auxiliary permutations from the probability space. -/
theorem experiment (hn : 0 < n) (hp : ∀ a b j, E a (pick a b j) ∧ E b (pick a b j))
    (out : Edge E → Bool → L) {Δ : ℝ} (hb : Bounds first out Δ) (hd : 0 ≤ Δ)
    (x : V → G) (y : L → G) (ε : Edge E → G) (F : Finset G)
    (h0 : 0 ∈ F) (he : ∀ a, ε a ∈ F)
    (ht : ∀ a, x (first a) + x (last a) = y (out a true) + y (out a false) + ε a) :
    H (Walk.Law.flat (Sample B (n+1) h)) (sumPath input pick x) ≤
      2 * n * Real.log (Fintype.card L) -
      Real.log ((Fintype.card (Noise n) : ℝ) / (1/(h:ℝ))^(n+1)) + Real.log (Fintype.card V) +
      n * Real.log (budget n (Fintype.card (Edge E)) (Fintype.card L) (1/h) Δ) +
      2 * Real.log (((Fintype.card V)^2 * (n • F).card : ℕ) : ℝ) := by
  let I : Noise n × B → ℕ → V := fun t => input t.2
  let Ω := Sample (Noise n × B) (n+1) h
  let J := steps I pick n hp
  let v : Ω → V := fun ω => path I pick n ω 0
  let π : Ω → Equiv.Perm (Slot (Fin n)) := fun ω => shuffle ω.1.1
  let Y : Ω → Slot (Fin n) → L := fun ω u =>
    out (J ((π ω).symm u).1 ω) ((π ω).symm u).2
  have hy (ω : Ω) (i : Fin n) (b : Bool) : Y ω (π ω (i,b)) = out (J i ω) b := by
    simp [Y]
  have hz (c c' : Noise n) (b : B) (d : Fin (n+1) → Fin h) :
      (fun i => J i ((c,b),d)) = (fun i => J i ((c',b),d)) := by
    funext i
    apply Subtype.ext
    exact Prod.ext ((drop_noise input pick ((c,b),d) _).trans
        (drop_noise input pick ((c',b),d) _).symm)
      ((drop_noise input pick ((c,b),d) (i.val+1)).trans (drop_noise input pick ((c',b),d) (i.val+1)).symm)
  have hq : 0 < (1/(h:ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos h))
  have hN : 0 < (Fintype.card (Noise n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := partner_of_steps (Walk.Law.flat Ω) first last out J v Y π hy
    (fun ω => shuffle_color ω.1.1) hn (follows I pick hp) hb hq hd hN
    (path_sequential I pick hp)
    (fun ω => noise_atom (fun w i => J i w) shuffle shuffle_injective hz ω)
    x y ε F h0 he ht
  have heq : partnerSum x last J v = fun ω => sumPath input pick x (ω.1.2,ω.2) := by
    rw [show partnerSum x last J v = sumPath I pick x from sum_path I pick x hp]
    funext ω
    exact sum_congr rfl (fun i _ => congrArg x (drop_noise input pick ω i.val))
  rw [heq,noise_entropy] at h
  exact h

end Draw

end Green27.Entropy
