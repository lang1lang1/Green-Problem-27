import Green27.EntropyUniform

/-! A concrete sample and permutation for the dispersed-output information bound. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy
namespace Draw
open Shuffle

variable {B V τ L : Type*} [Fintype B] [Nonempty B] [Fintype V] [DecidableEq V]
    [Fintype τ] [DecidableEq τ] [Fintype L] [DecidableEq L]
    {s q h : ℕ} [NeZero h]

abbrev Perm (s : ℕ) := Equiv.Perm (Slot (Fin s))

abbrev World (B : Type*) (s h q : ℕ) :=
  Sample (Perm s × Fin (s.choose q) × B) s h

def drawSet (X : B → Finset τ) (hx : ∀ b, (X b).card = s) (q : ℕ) (b : B) :
    Fin (s.choose q) ≃ (X b).powersetCard q :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,card_powersetCard,hx])

def base (X : B → Finset τ) (ω : World B s h q) := X ω.1.2.2

def subset (X : B → Finset τ) (hx : ∀ b, (X b).card = s) (ω : World B s h q) :=
  (drawSet X hx q ω.1.2.2 ω.1.2.1).val

def liftPath (U : ℕ → Sample B s h → V) (i : ℕ) (ω : World B s h q) :=
  U i (ω.1.2.2,ω.2)

def list (U : ℕ → Sample B s h → V) (ω : World B s h q) (i : Fin s) := liftPath U i.val ω

def permute (ω : World B s h q) := ω.1.1

def output (X : B → Finset τ) (U : ℕ → Sample B s h → V) (T : τ → V → Bool → L)
    (r : Finset τ → Fin s → τ) (ω : World B s h q) (u : Slot (Fin s)) :=
  let a := (permute ω).symm u
  T (r (base X ω) a.1) (list U ω a.1) a.2

omit [Fintype B] [Nonempty B] [Fintype V] [DecidableEq V] [NeZero h] in
lemma lift_adapted {U : ℕ → Sample B s h → V} (hu : Adapted U) :
    Adapted (liftPath (q := q) U) :=
  fun i ω ω' hb he => hu i (ω.1.2.2,ω.2) (ω'.1.2.2,ω'.2)
    (congrArg (fun z => z.2.2) hb) he

variable [NeZero (s.choose q)]

omit [Fintype τ] in
lemma law_base (X : B → Finset τ) (hx : Function.Injective X) (ω : World B s h q) :
    mass (Walk.Law.flat (World B s h q)) (base X) (base X ω) = (Fintype.card B:ℝ)⁻¹ :=
  uniform_base X hx ω.1.2.2

omit [Fintype V] [DecidableEq V] [Fintype τ] [Fintype L] in
lemma law_subset (X : B → Finset τ) (hx : ∀ b, (X b).card = s)
    (U : ℕ → Sample B s h → V) (T : τ → V → Bool → L) (r : Finset τ → Fin s → τ) :
    UniformGiven (Walk.Law.flat (World B s h q)) (pair (base X) (output X U T r))
      (subset X hx) (fun z => z.1.powersetCard q) := by
  apply uniform_sample
  · intros; rfl
  · exact fun c b t d => (drawSet X hx q b d).property
  · exact fun c b t d d' he => (drawSet X hx q b).injective (Subtype.ext he)
  · intro ω
    simp only [pair,base,card_powersetCard,hx,Fintype.card_fin]

def informationCost (s M h q : ℕ) (d Δ : ℝ) :=
  (s:ℝ) * Real.log (16 * (2 * (M : ℝ))^2 +
    (1/(h:ℝ))^2 * d * (4 * s * d)^2) -
    Real.log (((2*s).factorial:ℝ)*h^s) +
    2 * s * Real.log (1 + (Δ/h) / (q * (M : ℝ)⁻¹))

/-- The dependent draws may use any rule adapted to the base and earlier
digits. The only extra randomness is one uniform subset digit and one
uniform permutation of all output slots. -/
theorem information (X : B → Finset τ) (hx : ∀ b, (X b).card = s)
    (U : ℕ → Sample B s h → V) (hu : Adapted U)
    (E : τ → V → Prop) (T : τ → V → Bool → L) (r : Finset τ → Fin s → τ)
    (hr : ∀ b, Function.Injective (r (X b)) ∧ univ.image (r (X b)) = X b)
    {d Δ : ℝ} (hd : 0 < d) (hL : 0 < Fintype.card L)
    (hrows : ∀ i, (h:ℝ) ≤ ((partners E i).card : ℝ) ∧ ((partners E i).card : ℝ) ≤ d)
    (hpre : ∀ u v, preimages E T u v ≤ 4)
    (hdeg : ∀ i u, (((partners E i).filter (fun j => T i j true = u ∨ T i j false = u)).card : ℝ) ≤ Δ)
    (hq : 2 ≤ q)
    (hj : ∀ (ω : Sample B s h) (i : Fin s), E (r (X ω.1) i) (U i.val ω)) :
    condInfo (Walk.Law.flat (World B s h q)) (base X) (output X U T r) (subset X hx) ≤
      informationCost s (Fintype.card L) h q d Δ := by
  have hh : 0 < (h : ℝ) := Nat.cast_pos.mpr (NeZero.pos h)
  have hD : 0 < ((Fintype.card (Perm s) : ℝ) * h^s) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (pow_pos hh _)
  have hr' : ∀ x ∈ outcomes (base (q := q) (h := h) (s := s) X),
      Function.Injective (r x) ∧ univ.image (r x) = x := by
    intro x h
    obtain ⟨ω,-,rfl⟩ := mem_image.mp h
    exact hr ω.1.2.2
  have hcond := dispersed_information (Walk.Law.flat (World B s h q)) (base X) (subset X hx)
    (list U) permute (output X U T r) E T r hr' hd hh hD hL hrows hpre hdeg hq
    (law_subset X hx U T r) (fun ω i => hj (ω.1.2.2,ω.2) i)
    (by intros; simp [output])
    (fun ω => joint_record (liftPath U) (lift_adapted hu) (fun z =>
      ((drawSet X hx q z.2 z.1).val,X z.2)) ω)
    (fun x _ => joint (liftPath U) (lift_adapted hu) (fun z => X z.2.2) x)
  simpa only [Perm,Slot,Fintype.card_perm,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool, mul_comm s 2,informationCost] using hcond

end Draw

end Green27.Entropy
