import Green27.EntropyObservation

/-! Dense eligible rows give the external-set estimate through an explicit
partner path and two independent random permutations. -/

open Finset Real
open scoped Classical Pointwise
noncomputable section
universe u
namespace Green27.Entropy
namespace Draw
open Shuffle

variable {G V L : Type u} [AddCommGroup G] [DecidableEq G]
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype L] [DecidableEq L] {n h s q : ℕ}

def edgeOutput (E : V → V → Prop) (T : V → V → Bool → L) (e : Edge E) :=
  T (first e) (last e)

omit [Nonempty V] [Fintype L] in
lemma edge_bounds (E : V → V → Prop) (T : V → V → Bool → L) {Δ : ℝ}
    (hpre : ∀ u v, preimages E T u v ≤ 4)
    (hdeg : ∀ i u, (((partners E i).filter (fun j => T i j true = u ∨ T i j false = u)).card : ℝ) ≤ Δ) :
    Path.Bounds first (edgeOutput E T) Δ := by
  constructor
  · intro u w
    let F := fun i => (partners E i).filter fun j => T i j true = u ∧ T i j false = w
    let S := fun i => (F i).image (fun j => (i,j))
    apply le_trans _ (hpre u w)
    have hcard : (univ.biUnion S).card ≤ preimages E T u w :=
      card_biUnion_le.trans (sum_le_sum (fun i _ => card_image_le))
    apply le_trans _ hcard
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro e he
    exact mem_biUnion.mpr ⟨first e,mem_univ _,mem_image.mpr ⟨last e,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,e.property⟩,(mem_filter.mp he).2⟩,rfl⟩⟩
  · intro v u b
    apply le_trans _ (hdeg v u)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn last
    · intro e he
      obtain ⟨heq,ho⟩ := (mem_filter.mp he).2
      rw [← heq]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e.property⟩,?_⟩
      cases b
      · exact Or.inr ho
      · exact Or.inl ho
    · intro e he e' he' eq
      exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.1.trans (mem_filter.mp he').2.1.symm) eq)

omit [Nonempty V] in
lemma dense_common (E : V → V → Prop)
    (hr : ∀ i, 9 * Fintype.card V ≤ 10 * (partners E i).card)
    (hh : 5 * h ≤ 4 * Fintype.card V) (a b : V) :
    h ≤ ((univ : Finset V).filter fun j => E a j ∧ E b j).card := by
  have he : ((univ : Finset V).filter fun j => E a j ∧ E b j) =
      partners E a ∩ partners E b := by
    ext v
    simp [partners]
  rw [he]
  have hi := card_union_add_card_inter (partners E a) (partners E b)
  have hle := card_le_univ (partners E a ∪ partners E b)
  have ha := hr a
  have hb := hr b
  omega

def pathCost (E : V → V → Prop) (F : Finset G) (n h M : ℕ) (Δ : ℝ) :=
  2 * n * log M - log ((Fintype.card (Path.Noise n) : ℝ) / (1/(h:ℝ))^(n+1)) +
    log (Fintype.card V) +
    n * log (Path.budget n (Fintype.card (Edge E)) M (1/h) Δ) +
    2 * log (((Fintype.card V)^2 * (n • F).card : ℕ) : ℝ)

variable [NeZero h]

omit [Nonempty V] in
theorem dense_rule {B : Type u} [Fintype B] [Nonempty B] (hn : 0 < n)
    (E : V → V → Prop) (T : V → V → Bool → L)
    (x : V → G) (y : L → G) (ε : V → V → G)
    (he : ∀ i v, E i v → x i + x v = y (T i v true) + y (T i v false) + ε i v)
    (F : Finset G) (h0 : 0 ∈ F) (herr : ∀ i v, E i v → ε i v ∈ F)
    {Δ : ℝ} (hd : 0 ≤ Δ) (hr : ∀ i, 9 * Fintype.card V ≤ 10 * (partners E i).card)
    (hh : 5 * h ≤ 4 * Fintype.card V)
    (hpre : ∀ u v, preimages E T u v ≤ 4)
    (hdeg : ∀ i u, (((partners E i).filter (fun j => T i j true = u ∨ T i j false = u)).card : ℝ) ≤ Δ)
    (r : B → Fin (n+1) → V) :
    ∃ U : ℕ → Sample B (n+1) h → V, Adapted U ∧
      (∀ (ω : Sample B (n+1) h) (i : Fin (n+1)), E (r ω.1 i) (U i.val ω)) ∧
      H (Walk.Law.flat _) (totalPartner x U) ≤ pathCost E F n h (Fintype.card L) Δ := by
  obtain ⟨pick,hp⟩ := common E (dense_common E hr hh)
  let input (b : B) (i : ℕ) := if hi : i < n+1 then r b ⟨i,hi⟩ else r b 0
  refine ⟨fun i ω => path input pick n ω i,path_adapted input pick,?_,?_⟩
  · intro ω i
    have hmem := path_mem input pick hp ω i.val (by omega)
    simpa only [input,dite_eq_left i.isLt] using hmem
  · exact experiment input pick hn hp _ (edge_bounds E T hpre hdeg) hd x y
      (fun e => ε (first e) (last e)) F h0 (fun e => herr _ _ e.property)
      (fun e => he _ _ e.property)

/-- At the maximizing scale the large layer needs only the two explicit
numerical cost estimates. The sampling, reconstruction and conditional
laws are all obtained from the dense table. -/
theorem dense_external [Finite G] {A X R : Finset G} {k t r : ℕ} {C C₁ C₂ : ℝ}
    (hs : AtScale A k t) (ht : 128 ≤ t)
    (E : V → V → Prop) (T : V → V → Bool → L)
    (x : V ↪ G) (y : L → G) (ε : V → V → G)
    (hb : univ.map x ⊆ A) (hx : X ⊆ Walk.signed (univ.map x) + R)
    (he : ∀ i v, E i v → x i + x v = y (T i v true) + y (T i v false) + ε i v)
    (F : Finset G) (h0 : 0 ∈ F) (herr : ∀ i v, E i v → ε i v ∈ F)
    {Δ : ℝ} (hd : 0 ≤ Δ) (hr : ∀ i, 9 * Fintype.card V ≤ 10 * (partners E i).card)
    (hh : 5 * h ≤ 4 * Fintype.card V) (hL : 0 < Fintype.card L)
    (hpre : ∀ u v, preimages E T u v ≤ 4)
    (hdeg : ∀ i u, (((partners E i).filter (fun j => T i j true = u ∨ T i j false = u)).card : ℝ) ≤ Δ)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hc : 6*r + 2*(C₁+C₂) + 3 ≤ C)
    (hI : ∀ s, t/64 < s → s ≤ r*t → s ≤ Fintype.card V →
      informationCost s (Fintype.card L) h (t/64) (Fintype.card V) Δ ≤ C₁*t*(1+log ((k:ℝ)/t)))
    (hJ : ∀ n, t/64 < n+1 → n+1 ≤ r*t → n+1 ≤ Fintype.card V →
      pathCost E F n h (Fintype.card L) Δ ≤ C₂*t*(1+log ((k:ℝ)/t)))
    (hD : ∀ s ≤ r*t, Green27.E F s ≤ t) (hR : Green27.E R (r*t) ≤ t) :
    Green27.E X (r*t) ≤ Green27.E A t/4 + C*t*(1+log ((k:ℝ)/t)) := by
  suffices h : Green27.E X (r*t) ≤ Green27.E A t/4 + C*t*(1+log ((k:ℝ)/t)) +
      2 * ∑ _j ∈ (∅ : Finset ℕ), Green27.E F 0 by simpa using h
  apply observed_external.{u,u} hs hb univ_nonempty.map hx hR h₁ h₂ hc ∅ (fun _ => F) 0
  intro u₀ s 𝓑 hy hlarge
  simp only [sum_empty,add_zero]
  have hlen := hy.size.trans hy.length
  obtain ⟨a,ha⟩ := hy.nonempty
  let _ : Nonempty 𝓑 := ⟨⟨a,ha⟩⟩
  have hsize : s ≤ Fintype.card V := by
    have hle := card_le_card (hy.members _ ha).1
    rwa [(hy.members _ ha).2,card_map,card_univ] at hle
  have hrows (i : V) : (h:ℝ) ≤ ((partners E i).card : ℝ) ∧
      ((partners E i).card : ℝ) ≤ Fintype.card V :=
    ⟨Nat.cast_le.mpr (by have := hr i; omega),Nat.cast_le.mpr (card_le_univ _)⟩
  cases s with
  | zero => omega
  | succ n =>
    let _ : NeZero ((n+1).choose (t/64)) := ⟨(Nat.choose_pos hlarge.le).ne'⟩
    refine observation E T x x y ε hy.members he F herr (Nat.cast_pos.mpr Fintype.card_pos)
      hL hrows hpre hdeg (by omega) (hI _ hlarge hlen hsize) (hD _ hlen) ?_
    intro R
    obtain ⟨U,hu,hj,hz⟩ := dense_rule (by omega : 0 < n) E T x y ε he F h0 herr hd hr hh hpre hdeg R
    exact ⟨U,hu,hj,hz.trans (hJ n hlarge hlen hsize)⟩

end Draw

end Green27.Entropy
