import Green27.EntropyRatios
import Green27.GroupingStage

/-! Restriction of the prepared table to the selected rows. -/

open Finset Real
open scoped Classical Pointwise
noncomputable section
universe u
namespace Green27.Entropy
namespace Draw

variable {G : Type u} [AddCommGroup G] [DecidableEq G]
    {L : Type u} [DecidableEq L] {I P R : Finset L}
    {T : Walk.Table L} {Δ : ℝ} {J : R → Finset L}

def eligible (P : Finset L) (J : R → Finset L) (i : R) (v : P) := v.val ∈ J i

def outputRows (R P : Finset L) (T : Walk.Table L) (i : R) (v : P) := T i.val v.val

lemma row_card (i : R) (h : J i ⊆ P) : (Shuffle.partners (eligible P J) i).card = (J i).card := by
  have he : (Shuffle.partners (eligible P J) i).image Subtype.val = J i := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hw).2
    · intro hv
      exact mem_image.mpr ⟨⟨v,h hv⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  rw [← he,card_image_of_injective _ Subtype.val_injective]

lemma row_degree (hu : ∀ i : R, Grouping.Usable I T Δ i.val (J i)) (hd : 0 ≤ Δ)
    (i : R) (u : L) :
    (((Shuffle.partners (eligible P J) i).filter
      (fun j => outputRows R P T i j true = u ∨ outputRows R P T i j false = u)).card : ℝ) ≤ Δ := by
  let S := (Shuffle.partners (eligible P J) i).filter
      (fun j => outputRows R P T i j true = u ∨ outputRows R P T i j false = u)
  rcases S.eq_empty_or_nonempty with he | ⟨j,hj⟩
  · change (S.card:ℝ) ≤ _
    simpa [he] using hd
  obtain ⟨hj,hout⟩ := mem_filter.mp hj
  apply le_trans _ ((hu i).cap _ (mem_filter.mp hj).2 u hout)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro j hj
  obtain ⟨hj,ho⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨(hu i).subset (mem_filter.mp hj).2,ho⟩

lemma row_preimages (hu : ∀ i : R, Grouping.Usable I T Δ i.val (J i))
    (hpre : ∀ z, (Preparation.preimages I T z).card ≤ 4) (u v : L) :
    Shuffle.preimages (eligible P J) (outputRows R P T) u v ≤ 4 := by
  let f : R → Finset P := fun i => (Shuffle.partners (eligible P J) i).filter fun j =>
    outputRows R P T i j true = u ∧ outputRows R P T i j false = v
  have hc : Shuffle.preimages (eligible P J) (outputRows R P T) u v =
      (univ.sigma f).card := (card_sigma _ _).symm
  rw [hc]
  apply le_trans _ (hpre s(u,v))
  apply card_le_card_of_injOn (fun p => (p.1.val,p.2.val))
  · rintro ⟨i,j⟩ hp
    obtain ⟨hj,ha,hb⟩ := mem_filter.mp (mem_sigma.mp hp).2
    obtain ⟨hne,hj⟩ := mem_erase.mp ((hu i).subset (mem_filter.mp hj).2)
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨(hu i).input,hj,hne.symm⟩,
      Sym2.eq_iff.mpr (Or.inl ⟨ha,hb⟩)⟩
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ he
    have hi : i = k := Subtype.ext (Prod.mk.inj he).1
    have hj : j = l := Subtype.ext (Prod.mk.inj he).2
    rw [hi,hj]

variable {B V τ : Type u} [Fintype B] [Nonempty B] [Fintype V] [Nonempty V]
  {s h : ℕ} [NeZero h]

theorem independent_rule (E : τ → V → Prop)
    (hr : ∀ i, h ≤ (Shuffle.partners E i).card) (x : V → G)
    (P : Finset G) (hx : ∀ v, x v ∈ P) (r : B → Fin s → τ) :
    ∃ U : ℕ → Sample B s h → V, Adapted U ∧
      (∀ (ω : Sample B s h) (i : Fin s), E (r ω.1 i) (U i.val ω)) ∧
      H (Walk.Law.flat _) (totalPartner x U) ≤ Green27.E P s := by
  have each (i : τ) : ∃ f : Fin h ↪ V, ∀ j, E i (f j) := by
    have hs : Fintype.card (Fin h) ≤ Fintype.card (Shuffle.partners E i) := by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact hr i
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
    exact ⟨e.trans (Function.Embedding.subtype _),fun j => (mem_filter.mp (e j).property).2⟩
  choose f hf using each
  let U (i : ℕ) (ω : Sample B s h) :=
      if hi : i < s then f (r ω.1 ⟨i,hi⟩) (ω.2 ⟨i,hi⟩) else Classical.arbitrary V
  refine ⟨U,?_,?_,?_⟩
  · intro i ω ω' hb _
    simp only [U,dite_eq_left i.isLt,hb]
    exact (f _).injective.eq_iff
  · intro ω i
    simp only [U,dite_eq_left i.isLt]
    exact hf _ _
  · apply (entropy_le_log_card _ _).trans
    apply log_mono
    intro a ha
    obtain ⟨ω,-,rfl⟩ := mem_image.mp ha
    exact mem_nsmul.mpr ⟨(fun i => ⟨_,hx (U i.val ω)⟩),by rw [List.sum_ofFn]; rfl⟩

end Draw

end Green27.Entropy
