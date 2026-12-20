import Green27.EntropyOutput
import Green27.EntropyExternal

/-! The table identity and the observed support law. -/

open Finset
open scoped Classical Pointwise
noncomputable section
universe u
namespace Green27.Entropy
namespace Draw
open Shuffle

section Relabel

variable {Ω α β γ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma entropy_relabel (P : Walk.Law Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    H P (fun ω => f (X ω)) = H P X :=
  le_antisymm (entropy_mono _ _ _ fun _ _ e => congrArg f e)
    (entropy_mono _ _ _ fun _ _ e => hf e)

lemma cond_relabel {δ : Type*} [DecidableEq δ] (P : Walk.Law Ω) (X : Ω → α)
    (Y : Ω → γ) (f : α → β) (g : γ → δ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    cond P (fun ω => f (X ω)) (fun ω => g (Y ω)) = cond P X Y := by
  unfold cond
  exact congrArg₂ (· - ·) (entropy_relabel P (pair Y X) (Prod.map g f)
    (Function.Injective.prodMap hg hf)) (entropy_relabel P Y g hg)

lemma info_relabel (P : Walk.Law Ω) (X W : Ω → α) (Y : Ω → γ)
    (f : α → β) (hf : Function.Injective f) :
    condInfo P (fun ω => f (X ω)) Y (fun ω => f (W ω)) = condInfo P X Y W := by
  unfold condInfo
  exact congrArg₂ (· - ·) (cond_relabel P X W f f hf hf)
    (cond_relabel P X (pair W Y) f (Prod.map f id) hf
      (Function.Injective.prodMap hf Function.injective_id))

end Relabel

variable {G τ V L B : Type u} [AddCommGroup G] [DecidableEq G] [Fintype τ]
    [DecidableEq τ] [Nonempty τ] [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] [Fintype B] [Nonempty B]
    {s h q : ℕ} [NeZero h]

def enumerate (s : ℕ) (X : Finset τ) (i : Fin s) : τ :=
  if hx : X.card = s then ((X.equivFinOfCardEq hx).symm i).val else Classical.arbitrary τ

omit [Fintype τ] in
lemma enumerate_image (X : Finset τ) (hx : X.card = s) :
    Function.Injective (enumerate s X) ∧ univ.image (enumerate s X) = X := by
  let e := (X.equivFinOfCardEq hx).symm
  have he (i : Fin s) : enumerate s X i = (e i).val := by simp [enumerate,hx,e]
  constructor
  · intro i j eq
    rw [he,he] at eq
    exact e.injective (Subtype.ext eq)
  · ext x
    constructor
    · intro h
      obtain ⟨i,-,rfl⟩ := mem_image.mp h
      rw [he]
      exact (e i).property
    · intro h
      exact mem_image.mpr ⟨e.symm ⟨x,h⟩,mem_univ _,by rw [he,e.apply_symm_apply]⟩

def totalPartner (x : V → G) (U : ℕ → Sample B s h → V) (ω : Sample B s h) :=
  ∑ i : Fin s, x (U i.val ω)

def totalError (ε : τ → V → G) (X : B → Finset τ) (U : ℕ → Sample B s h → V)
    (ω : World B s h q) :=
  ∑ i : Fin s, ε (enumerate s (base X ω) i) (list U ω i)

def readList (y : L → G) (Y : Slot (Fin s) → L) := ∑ a, y (Y a)

omit [Fintype τ] [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    [Fintype B] [Nonempty B] [DecidableEq G] [NeZero h] in
lemma read_identity (X : B → Finset τ) (hx : ∀ b, (X b).card = s)
    (U : ℕ → Sample B s h → V)
    (E : τ → V → Prop) (T : τ → V → Bool → L)
    (x : τ ↪ G) (z : V → G) (y : L → G) (ε : τ → V → G)
    (he : ∀ i v, E i v → x i + z v = y (T i v true) + y (T i v false) + ε i v)
    (hj : ∀ (ω : Sample B s h) (i : Fin s), E (enumerate s (X ω.1) i) (U i.val ω))
    (ω : World B s h q) :
    (∑ a ∈ (base X ω).map x, a) = readList y (output X U T (enumerate s) ω)
      - totalPartner z U (ω.1.2.2,ω.2) + totalError ε X U ω := by
  obtain ⟨hinj,hs⟩ := enumerate_image (base X ω) (hx ω.1.2.2)
  rw [sum_map,← hs,sum_image hinj.injOn]
  unfold readList
  rw [← Equiv.sum_comp (permute ω),Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,output,Equiv.symm_apply_apply]
  unfold totalError totalPartner
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have eq := he _ _ (hj (ω.1.2.2,ω.2) i)
  dsimp only [base,list,liftPath] at *
  rw [sub_add_eq_add_sub]
  exact eq_sub_iff_add_eq.mpr eq

variable [NeZero (s.choose q)]

omit [Fintype V] [DecidableEq V] in
lemma partner_entropy (z : V → G) (U : ℕ → Sample B s h → V) :
    H (Walk.Law.flat (World B s h q)) (fun ω => totalPartner z U (ω.1.2.2,ω.2)) =
      H (Walk.Law.flat _) (totalPartner z U) := by
  let D := Fin (s.choose q)
  let T := Fin s → Fin h
  let Z := fun ω : (D × B) × T => totalPartner z U (ω.1.2,ω.2)
  exact (Path.noise_entropy (C := Perm s) Z).trans
    (Path.noise_entropy (C := D) (totalPartner z U))

/-- An adapted partner rule valid for the enumerated inputs suffices.
All sample, shuffle, and reconstruction requirements follow from the
experiment and the identities on individual rows. -/
theorem observation {𝓑 : Finset (Finset G)} [Nonempty 𝓑]
    (E : τ → V → Prop) (T : τ → V → Bool → L)
    (x : τ ↪ G) (z : V → G) (y : L → G) (ε : τ → V → G)
    (hx : ∀ S ∈ 𝓑, S ⊆ univ.map x ∧ S.card = s)
    (he : ∀ i v, E i v → x i + z v = y (T i v true) + y (T i v false) + ε i v)
    (F : Finset G) (herr : ∀ i v, E i v → ε i v ∈ F)
    {d Δ I J D : ℝ} (hd : 0 < d) (hL : 0 < Fintype.card L)
    (hrows : ∀ i, (h:ℝ) ≤ ((partners E i).card : ℝ) ∧ ((partners E i).card : ℝ) ≤ d)
    (hpre : ∀ u v, preimages E T u v ≤ 4)
    (hdeg : ∀ i u, (((partners E i).filter (fun j => T i j true = u ∨ T i j false = u)).card : ℝ) ≤ Δ)
    (hq : 2 ≤ q) (hI : informationCost s (Fintype.card L) h q d Δ ≤ I)
    (hD : Green27.E F s ≤ D)
    (hdraw : ∀ r : 𝓑 → Fin s → τ, ∃ U : ℕ → Sample 𝓑 s h → V, Adapted U ∧
      (∀ (ω : Sample 𝓑 s h) (i : Fin s), E (r ω.1 i) (U i.val ω)) ∧
      H (Walk.Law.flat _) (totalPartner z U) ≤ J) :
    Nonempty (Observation.{u,u} 𝓑 q I J D) := by
  let X : 𝓑 → Finset τ := fun S => univ.filter (fun a => x a ∈ S.val)
  have hm (S : 𝓑) : (X S).map x = S.val := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
      exact (mem_filter.mp hb).2
    · intro ha
      obtain ⟨b,-,rfl⟩ := mem_map.mp ((hx _ S.property).1 ha)
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hc (S : 𝓑) : (X S).card = s := by
    rw [← card_map (f := x),hm]
    exact (hx _ S.property).2
  let r := fun S => enumerate s (X S)
  obtain ⟨U,hu,hj,hz⟩ := hdraw r
  let P := Walk.Law.flat (World 𝓑 s h q)
  let Y := output (q := q) X U T (enumerate s)
  let W := subset (h := h) (q := q) X hc
  refine ⟨{
      Ω := World 𝓑 s h q
      α := Slot (Fin s) → L
      law := P
      X := fun ω => (base X ω).map x
      W := fun ω => (W ω).map x
      Y := Y
      Z := fun ω => totalPartner z U (ω.1.2.2,ω.2)
      U := totalError ε X U
      readOut := readList y
      support := ?_
      uniform := ?_
      sample := ?_
      identity := read_identity X hc U E T x z y ε he hj
      information := ?_
      partners := (partner_entropy z U).trans_le hz
      errors := ?_ }⟩
  · intro ω
    rw [base,hm]
    exact ω.1.2.2.property
  · intro ω
    simp only [base,hm]
    rw [uniform_base (fun S : 𝓑 => S.val) Subtype.val_injective _,Fintype.card_coe]
  · intro ω
    have hw : W ω ⊆ base X ω ∧ (W ω).card = q :=
      mem_powersetCard.mp (drawSet X hc q ω.1.2.2 ω.1.2.1).property
    exact ⟨map_subset_map.mpr hw.1,(card_map _).trans hw.2⟩
  · rw [info_relabel P (base X) W Y _ (map_injective x)]
    exact (information X hc U hu E T _ (fun b => enumerate_image _ (hc b))
      hd hL hrows hpre hdeg hq hj).trans hI
  · apply le_trans _ hD
    apply log_mono
    intro a ha
    obtain ⟨ω,-,rfl⟩ := mem_image.mp ha
    exact mem_nsmul.mpr ⟨(fun i => ⟨_,herr _ _ (hj (ω.1.2.2,ω.2) i)⟩),
      by rw [List.sum_ofFn]; rfl⟩

end Draw

end Green27.Entropy
