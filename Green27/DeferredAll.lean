import Green27.DeferredPhase

/-! Construction of the full elimination trace. The starting partition
supplies only the exceptional blocks, frozen targets and their levels. -/

namespace Green27.Elimination
open Finset Real
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A O P : Finset G} {a : Frame G} {F : ℕ → Finset G}
variable {k H : ℕ} {r g c C D : ℝ}

omit [AddCommGroup G] [DecidableEq G] in
lemma phase_costs {p : ℕ → ℕ} {u z : ℕ → ℕ → ℕ}
    (hr : 81 ≤ r) (hg : 0 ≤ g)
    (hs : ∀ t < 6, phaseSchedule r g u z p t)
    (hP : P.card ≤ ∑ t ∈ range 6, charge p z t) :
    (∑ j ∈ range 6, (p j:ℝ)) ≤ 6*(1+48*log r/log (46/45)) ∧
    (P.card:ℝ) ≤ (∑ j ∈ range 6, (p j:ℝ)) + 66240*(r^49 + g/r^25) := by
  have hsch := fun t ht => (hs t ht).1
  have hstart := fun t ht => (hs t ht).2
  refine ⟨phase_chain_rounds hr u z p hsch hstart,?_⟩
  have hm := exceptional_marks (by linarith : 0 < r) hg u z p hsch
  have he := (Nat.cast_le (α:=ℝ)).mpr hP
  unfold charge at he
  rw [sum_add_distrib,← mul_sum] at he
  push_cast at he
  linarith

theorem all_rounds [Finite G] (h : Exceptional A O a F H)
    (hk : 0 < k) (hn : A.card ≤ k^2) (ha : NoUniqueSums A)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac)
    (hW : (((A \ O).image a.q).card:ℝ) ≤ g)
    (hr : 81 ≤ r) (hc : r^50 ≤ c*k) (hx : ((O.image a.x).card:ℝ) ≤ 3*r^97)
    (hH : 1 ≤ H) (hkD : (k:ℝ) ≤ D) (hD : 2 ≤ D)
    (hc0 : 0 ≤ c) (hC : 0 ≤ C)
    (h0 : F 0 ⊆ {0}) (hf : ∀ j, ((F (j+1)).card:ℝ) ≤ C*cutoff D j) :
    ∃ (P Q : Finset G) (b e : Frame G) (p f : ℕ → ℕ) (u z : ℕ → ℕ → ℕ),
      Phases A P a p 6 b ∧ Levels A P b f 0 H e ∧
      (∀ t, Schedule (g+(6+c)*k) (cutoff D t) (u t) (z t) (f t)) ∧
      (∀ t, (u t 0:ℝ) ≤ (9+(C+(6+c)))*cutoff D t) ∧
      (∑ j ∈ range 6, (p j:ℝ)) ≤ 6*(1+48*log r/log (46/45)) ∧
      (P.card:ℝ) ≤ ((∑ j ∈ range 6, (p j:ℝ)) + 66240*(r^49 + (g+6*k)/r^25)) +
        (H * (roundsPerLevel (9+(C+(6+c))):ℝ) + 22080*(g+(6+c)*k)/√D) ∧
      (Q.card:ℝ) ≤ 3*D ∧ ∀ y ∈ A, e.q y ∈ Q := by
  let W := (A \ O).image a.q
  let F' := fun t => F t ∩ W
  have h' : Exceptional A O a F' H := by
    refine ⟨h.sub,h.free,?_⟩
    intro y hy
    obtain ⟨hy',ht,hf⟩ := h.fixed _ hy
    exact ⟨hy',ht,mem_inter.mpr ⟨hf,mem_image_of_mem _ hy⟩⟩
  obtain ⟨U,P,E,b,p,u,z,hb,_,hU,hE,hph,hsch,hcost⟩ := exceptional_from h' hk hn ha hp
    (W:=W) (fun _ => inter_subset_right) hW hr hc hx 6 le_rfl
  have hg : 0 ≤ g := (Nat.cast_nonneg _).trans hW
  obtain ⟨hp',hP⟩ := phase_costs hr (by positivity : 0 ≤ g+6*k) hsch hcost
  have hE' : (E.card:ℝ) ≤ (6+c)*k := by
    simp [allowance] at hE
    linarith
  have hWE : ((W ∪ E).card:ℝ) ≤ g + (6+c)*k := by
    have hcard := (Nat.cast_le (α:=ℝ)).mpr (card_union_le W E)
    rw [Nat.cast_add] at hcard
    exact hcard.trans (add_le_add hW hE')
  let T := topNames F' E H
  have hT (t : ℕ) : T t ⊆ W ∪ E :=
    union_subset_union inter_subset_right (by split <;> simp)
  have hT0 : T 0 ⊆ {0} := by
    simpa [T,topNames,show 0 ≠ H by omega] using (show F' 0 ⊆ {0} from inter_subset_left.trans h0)
  have hTcard (t : ℕ) : ((T (t+1)).card:ℝ) ≤ (C+(6+c))*cutoff D t := by
    have hsub : T (t+1) ⊆ F (t+1) ∪ E :=
      union_subset_union inter_subset_left (by split <;> simp)
    have hu := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.cast_add] at hu
    rw [add_mul (C:ℝ)]
    exact hu.trans (add_le_add (hf t) (hE'.trans
      (mul_le_mul_of_nonneg_left (hkD.trans (cutoff_le hD t)) (by positivity))))
  have hinit (y : G) (hy : y ∈ A) : b.x y = y ∧ b.tag y ≤ H ∧ b.q y ∈ T (b.tag y) :=
    hb.fixed _ (by simpa [hU rfl] using hy)
  obtain ⟨P',Q,e,f,u',z',hl,hsc,hu,hP',hQ,he⟩ := descending hk hn hkD hD ha hp hT hWE
    (by positivity : 0 ≤ C+(6+c)) hTcard hT0 hinit
  refine ⟨P ∪ P',Q,b,e,p,f,u',z',hph.mono subset_union_left,hl.mono subset_union_right,
    hsc,hu,hp',?_,hQ,he⟩
  have hcard := (Nat.cast_le (α:=ℝ)).mpr (card_union_le P P')
  rw [Nat.cast_add] at hcard
  exact hcard.trans (add_le_add hP hP')

end
end Green27.Elimination
