import Green27.DeferredActivation

/-! Construction of the descending schedule and terminal representatives. -/

namespace Green27.Elimination
open Finset Real
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A V O W P : Finset G} {a b : Frame G} {Z F : ℕ → Finset G}
variable {k H j n : ℕ} {D C M : ℝ}

lemma Levels.congr {p q : ℕ → ℕ} (h : Levels A P a p j n b)
    (he : ∀ t ≥ j, p t = q t) : Levels A P a q j n b := by
  induction h with
  | nil => exact .nil _
  | @step i j b c e h ha hr ih =>
    rw [he _ le_rfl] at hr
    exact .step (ih fun t ht => he t (by omega)) ha hr

lemma cutoff_le (hd : 2 ≤ D) (j : ℕ) : D ≤ cutoff D j :=
  le_mul_of_one_le_right (by linarith) (one_le_pow₀ (one_le_pow₀ (by norm_num)))

lemma cutoff_shift (D : ℝ) (j : ℕ) : cutoff D (j+1) = 8 * cutoff D j := by
  unfold cutoff
  rw [pow_succ]
  ring

omit [AddCommGroup G] in
lemma entry_bound (h : Ready A V O (below F (j+1)) k H a)
    (hk : 0 < k) (hn : A.card ≤ k^2) (hkD : (k:ℝ) ≤ D) (hD : 2 ≤ D)
    (hv : (V.card:ℝ) ≤ cutoff D (j+1))
    (hf : ((F (j+1)).card : ℝ) ≤ C * cutoff D j) :
    ((entry A V O a k H F j).card:ℝ) ≤ (9+C) * cutoff D j := by
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr (entry_card A V O a k H F j)
  have h₂ := ((Nat.cast_le (α:=ℝ)).mpr (large_le a hk hn h.sub)).trans hkD
  rw [cutoff_shift] at hv
  push_cast at h₁
  linarith [cutoff_le hD j]

def charge (p : ℕ → ℕ) (z : ℕ → ℕ → ℕ) (t : ℕ) :=
  p t + 2 * ∑ i ∈ range (p t), z t i

/-- All levels in the interval [j, j+i) are activated in decreasing order. -/
theorem descend_from [Finite G] (h : Ready A V O (below F H) k H a)
    (s : Stage A V O W (a.state A).stored a)
    (hk : 0 < k) (hn : A.card ≤ k^2) (hkD : (k:ℝ) ≤ D) (hD : 2 ≤ D)
    (ha : NoUniqueSums A) (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac)
    (hv : (V.card:ℝ) ≤ cutoff D H) (hw : ∀ t, F t ⊆ W)
    (hW : (W.card:ℝ) ≤ M) (hc : 0 ≤ C)
    (hf : ∀ j, ((F (j+1)).card : ℝ) ≤ C * cutoff D j)
    (j i : ℕ) (hi : j+i = H) :
    ∃ (U O' P : Finset G) (b : Frame G) (p : ℕ → ℕ) (u z : ℕ → ℕ → ℕ),
      Ready A U O' (below F j) k H b ∧ Stage A U O' W (a.state A).stored b ∧
      (U.card:ℝ) ≤ cutoff D j ∧ Levels A P a p j i b ∧
      (∀ t, Schedule M (cutoff D t) (u t) (z t) (p t)) ∧
      (∀ t, (u t 0:ℝ) ≤ (9+C)*cutoff D t) ∧
      P.card ≤ ∑ t ∈ range i, charge p z (j+t) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.add_zero] at hi
    subst j
    exact ⟨V,O,∅,a,fun _ => 0,fun _ _ => 0,fun _ _ => 0,h,s,hv,.nil _,
      fun _ _ ht => (Nat.not_lt_zero _ ht).elim,fun t => by
        rw [Nat.cast_zero]
        have := cutoff_le hD t
        exact mul_nonneg (by linarith) (by linarith),by simp⟩
  | succ i ih =>
    obtain ⟨U,O',P,b,p,u,z,hr,hs,hU,hl,hsch,hb,hcost⟩ := ih (j+1) (by omega)
    have hentry := entry_bound hr hk hn hkD hD hU (hf j)
    have hM := ((Nat.cast_le (α:=ℝ)).mpr (card_le_card (entry_subset hs hr hw))).trans hW
    obtain ⟨U',b',P',r,c,w,hr',hs',ht,hsc,he,hU',hcost'⟩ :=
      hr.promote.iterate (hs.promote hr hw) ha hp hM hW (hD.trans (cutoff_le hD j))
    let p' := Function.update p j r
    let u' := Function.update u j c
    let z' := Function.update z j w
    have hnew : Levels A P a p' (j+1) i b :=
      hl.congr (fun t ht => by simp [p',show t ≠ j by omega])
    have hrun : Rounds A (P ∪ P') (a.state A).stored (promote b H j) (p' j) b' := by
      simpa [p'] using ht.mono (show P' ⊆ P ∪ P' from subset_union_right)
    refine ⟨U',opened A O' b j,P ∪ P',b',p',u',z',hr',hs',hU',
      .step (hnew.mono subset_union_left) (promote_activate _ _ _ _) hrun,?_,?_,?_⟩
    · intro t
      by_cases he : t = j
      · subst t
        simpa [p',u',z'] using hsc
      simpa [p',u',z',he] using hsch t
    · intro t
      by_cases het : t = j
      · subst t
        simpa [u',he] using hentry
      simpa [u',het] using hb t
    · rw [sum_range_succ']
      have htail : ∑ x ∈ range i, charge p' z' (j+(x+1)) =
          ∑ x ∈ range i, charge p z (j+1+x) := by
        apply sum_congr rfl
        intro x _
        simp [charge,p',z',show j+1+x = j+(x+1) by omega]
      rw [htail,Nat.add_zero]
      refine (card_union_le P P').trans (Nat.add_le_add hcost ?_)
      simpa [charge,p',z'] using hcost'

omit [AddCommGroup G] [DecidableEq G] in
lemma charged_bound {p : ℕ → ℕ} {u z : ℕ → ℕ → ℕ} {P : Finset G}
    (hM : 0 ≤ M) (hD : 2 ≤ D) (hc : 1 ≤ C)
    (hs : ∀ t, Schedule M (cutoff D t) (u t) (z t) (p t))
    (hb : ∀ t, (u t 0:ℝ) ≤ C * cutoff D t)
    (hcost : P.card ≤ ∑ t ∈ range H, charge p z t) :
    (P.card:ℝ) ≤ H * (roundsPerLevel C:ℝ) + 22080 * M / √D := by
  have h₁ : (∑ t ∈ range H, (p t:ℝ)) ≤ H * (roundsPerLevel C:ℝ) := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (range H) (fun t => (p t:ℝ))
      (roundsPerLevel C) (fun t _ => Nat.cast_le.mpr
        ((hs t).level_rounds (by have := cutoff_le hD t; linarith) hc (hb t)))
  have h₂ := level_marks (by linarith : 0 < D) hM u z p H (fun t _ => hs t)
  have h₃ := (Nat.cast_le (α:=ℝ)).mpr hcost
  unfold charge at h₃
  rw [sum_add_distrib,← mul_sum] at h₃
  push_cast at h₃
  rw [show 22080 * M / √D = 2*(11040*M/√D) by ring]
  linarith

lemma terminal_set (h : Ready A V O (below F 0) k H a) (hk : 0 < k)
    (hn : A.card ≤ k^2) (hD : (k:ℝ) ≤ D) (hf : F 0 ⊆ {0})
    (hv : (V.card:ℝ) ≤ cutoff D 0) :
    ∃ Q : Finset G, (Q.card:ℝ) ≤ 3*D ∧ ∀ y ∈ A, a.q y ∈ Q := by
  refine ⟨insert 0 (V ∪ large O a k),?_,?_⟩
  · have hcard := (card_insert_le 0 _).trans
      (Nat.add_le_add_right ((card_union_le V _).trans
        (Nat.add_le_add_left (large_le a hk hn h.sub) _)) 1)
    have h := (Nat.cast_le (α:=ℝ)).mpr hcard
    push_cast at h
    simp [cutoff] at hv
    linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  · intro y hy
    rcases h.targets y hy with he | ⟨ho,hq,_,hv⟩
    · unfold below at he
      split at he
      · rename_i hle
        rw [show a.tag y = 0 by omega] at he
        exact mem_insert.mpr (.inl (mem_singleton.mp (hf he)))
      · simp at he
    rw [hq]
    exact mem_insert_of_mem (mem_union.mpr (hv.imp_right
      fun hbig => mem_filter.mpr ⟨mem_image_of_mem _ ho,hbig⟩))

theorem descending [Finite G] (hk : 0 < k) (hn : A.card ≤ k^2)
    (hkD : (k:ℝ) ≤ D) (hD : 2 ≤ D)
    (ha : NoUniqueSums A) (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac)
    (hw : ∀ t, F t ⊆ W) (hW : (W.card:ℝ) ≤ M) (hc : 0 ≤ C)
    (hf : ∀ j, ((F (j+1)).card : ℝ) ≤ C * cutoff D j)
    (h0 : F 0 ⊆ {0})
    (hinit : ∀ y ∈ A, a.x y = y ∧ a.tag y ≤ H ∧ a.q y ∈ F (a.tag y)) :
    ∃ (P Q : Finset G) (b : Frame G) (p : ℕ → ℕ) (u z : ℕ → ℕ → ℕ),
      Levels A P a p 0 H b ∧
      (∀ t, Schedule M (cutoff D t) (u t) (z t) (p t)) ∧
      (∀ t, (u t 0:ℝ) ≤ (9+C)*cutoff D t) ∧
      (P.card:ℝ) ≤ H * (roundsPerLevel (9+C):ℝ) + 22080*M/√D ∧
      (Q.card:ℝ) ≤ 3*D ∧ ∀ y ∈ A, b.q y ∈ Q := by
  have h : Ready A ∅ ∅ (below F H) k H a := by
    refine ⟨empty_subset _,fun i => (notMem_empty _ i.property).elim,?_,
      fun y hy _ => (hinit _ hy).1⟩
    intro y hy
    exact .inl (by simpa [below,(hinit _ hy).2.1] using (hinit _ hy).2.2)
  have hs := h.stage (W:=W) (fun y hy => (notMem_empty y hy).elim)
    (fun y hy _ => hw _ (hinit _ hy).2.2)
  obtain ⟨V,O,P,b,p,u,z,hr,_,hv,hl,hsc,hb,hm⟩ :=
    descend_from h hs hk hn hkD hD ha hp (by simp; have := cutoff_le hD H; linarith)
      hw hW hc hf 0 H (Nat.zero_add H)
  obtain ⟨Q,hQ,he⟩ := terminal_set hr hk hn hkD h0 hv
  simp only [Nat.zero_add] at hm
  exact ⟨P,Q,b,p,u,z,hl,hsc,hb,charged_bound ((Nat.cast_nonneg _).trans hW)
    hD (by linarith) hsc hb hm,hQ,he⟩

end
end Green27.Elimination
