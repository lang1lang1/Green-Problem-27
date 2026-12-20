import Green27.EntropyTable

/-! The external alphabet obtained from entropic support observations. -/

open Finset Real
open scoped Classical Pointwise
noncomputable section
universe u
namespace Green27.Grouping
open Walk Elimination Entropy Entropy.Draw

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    {d : First A} {a : Alphabet G} {t J b r e h m : ℕ} {C Δ : ℝ}
    {R : Finset G} {S U : Finset d.p.S}

def label (S : Finset d.p.S) : S ↪ G :=
  ⟨fun i => i.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩

def err (d : First A) (S U : Finset d.p.S) (i : S) (v : U) :=
  i.val.val + v.val.val - ((d.T i.val v.val true).val + (d.T i.val v.val false).val)

lemma err_eq (i : S) (v : U) :
    label S i + label U v =
      (outputRows S U d.T i v true).val + (outputRows S U d.T i v false).val + err d S U i v := by
  unfold outputRows err label
  simp
  rfl

lemma err_mem {Q : S → Finset d.p.S} (hu : ∀ i : S, Usable d.I d.T Δ i.val (Q i))
    (i : S) (v : U) (hv : Draw.eligible U Q i v) :
    err d S U i v ∈ early d :=
  d.table.equation _ (hu i).input _ ((hu i).subset hv)

set_option maxHeartbeats 600000 in
theorem source_of_rows [NeZero h] (hx : a.X = signed (S.image Subtype.val))
    (hs : S.Nonempty) (hR : early d ⊆ R) (ht : 128 ≤ t) (hk : t ≤ K A.card)
    (her : ∀ v ≤ r*t, E (early d) v ≤ t) (hlen : r*t ≤ errorLength a.s b t)
    (hC : sourceCost (2^J) r ≤ C) (hm : 0 < m) (hd : 0 ≤ Δ)
    (hratio : Ratios (Fintype.card d.p.S) m h t (factor (2^J) (K A.card) t) Δ)
    (Q : S → Finset d.p.S) (hu : ∀ i, Usable d.I d.T Δ i.val (Q i))
    (hq : ∀ i, Q i ⊆ U) (hsize : ∀ i, h ≤ (Q i).card ∧ (Q i).card ≤ m)
    (rule : ∀ (s : ℕ), t/64 < s → s ≤ r*t → s ≤ S.card →
      ∀ (B : Type u) [Fintype B] [Nonempty B], ∀ f : B → Fin s → S,
        ∃ Z : ℕ → Sample B s h → U, Adapted Z ∧
          (∀ (ω : Sample B s h) (i : Fin s), Draw.eligible U Q (f ω.1 i) (Z i.val ω)) ∧
          H (Walk.Law.flat _) (totalPartner (label U) Z) ≤
            pathRate (2^J) r*t*(1+log ((K A.card:ℝ)/t)) + ∑ j ∈ a.s, E (a.F j) e) :
    ExternalSource A R a t J b r e C := by
  have hsub : S.image Subtype.val ⊆ A :=
    image_subset_iff.mpr fun i _ => d.p.sub i.property
  have hnon : (S.image Subtype.val).Nonempty := hs.image _
  have hxe : a.X ⊆ signed (S.image Subtype.val) + R := by
    rw [hx]
    exact subset_add_left _ (hR (early_zero d))
  have h₂ : 0 ≤ pathRate (2^J) r := (by norm_num : (0:ℝ) ≤ 7).trans (pathRate_lower _ _)
  refine .entropy _ hsub hnon hxe hlen _ _ (infoRate_nonneg (2^J) r) h₂ hC ?_
  intro u₀ s 𝓑 hy hlarge
  have hlen' := hy.size.trans hy.length
  obtain ⟨Y,hY⟩ := hy.nonempty
  let _ : Nonempty 𝓑 := ⟨⟨Y,hY⟩⟩
  let _ : Nonempty S := hs.to_subtype
  let _ : NeZero (s.choose (t/64)) := ⟨(Nat.choose_pos hlarge.le).ne'⟩
  have hL : 0 < Fintype.card d.p.S := by
    rw [Fintype.card_coe]
    exact card_pos.mpr ⟨hs.choose.val,hs.choose.property⟩
  have hsize' : s ≤ S.card := by
    have hle := (card_le_card (hy.members _ hY).1).trans card_image_le
    rwa [(hy.members _ hY).2] at hle
  have hmap : univ.map (label S) = S.image Subtype.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,-,rfl⟩ := mem_map.mp hz
      exact mem_image_of_mem _ i.property
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_map.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩
  have hcost := information_rate (by exact Nat.one_le_pow J 2 (by decide) : 1 ≤ (2:ℕ)^J) ht hk hL hm (NeZero.pos h)
    hd hlarge hlen' hratio
  refine observation (Draw.eligible U Q) (outputRows S U d.T) (label S) (label U)
    Subtype.val (err d S U) ?_ (fun i v _ => err_eq i v) (early d) (err_mem hu)
    (Nat.cast_pos.mpr hm) hL ?_ (row_preimages hu d.multiplicity) (row_degree hu hd)
    (by omega) hcost (her s hlen') (rule s hlarge hlen' hsize' 𝓑)
  · rw [hmap]
    exact hy.members
  · intro i
    rw [row_card i (hq i)]
    exact ⟨Nat.cast_le.mpr (hsize i).1,Nat.cast_le.mpr (hsize i).2⟩

end Green27.Grouping
