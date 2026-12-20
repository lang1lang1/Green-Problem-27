import Green27.DeferredDescent

/-! Exceptional phases. At each boundary the remaining ordinary
labels keep a representative and the others pass to their frozen
formula. The new free representatives all receive the top tag. -/

namespace Green27.Elimination
open Finset Real
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {A V O W P E : Finset G} {a b : Frame G} {Z F : ℕ → Finset G}
variable {k H j i : ℕ} {r g c : ℝ}

structure Exceptional (A O : Finset G) (a : Frame G) (F : ℕ → Finset G) (H : ℕ) : Prop where
  sub : O ⊆ A
  free : ∀ y ∈ O, a.q y = a.x y ∧ a.tag y = H
  fixed : ∀ y ∈ A \ O, a.x y = y ∧ a.tag y ≤ H ∧ a.q y ∈ F (a.tag y)

def openedSmall (O : Finset G) (a : Frame G) (k : ℕ) :=
  active (O.image a.x) O k a

omit [AddCommGroup G] in
lemma Exceptional.ready (h : Exceptional A O a F H) (k : ℕ) :
    Ready A (openedSmall O a k) O (below F H) k H a := by
  refine ⟨h.sub,active_small _ _ _ _,?_,fun _ hy ho => (h.fixed _ (mem_sdiff.mpr ⟨hy,ho⟩)).1⟩
  intro y hy
  by_cases ho : y ∈ O
  · exact .inr ⟨ho,(h.free _ ho).1,(h.free _ ho).2,
      active_or_big ho (.inl (mem_image_of_mem _ ho))⟩
  have hf := h.fixed _ (mem_sdiff.mpr ⟨hy,ho⟩)
  exact .inl (by simpa [below,hf.2.1] using hf.2.2)

def topNames (F : ℕ → Finset G) (E : Finset G) (H t : ℕ) :=
  F t ∪ if t = H then E else ∅

def pending (O V : Finset G) (b : Frame G) (H i : ℕ) :=
  O.filter fun y => i < 6 ∧ b.x y ∈ V ∧ b.q y = b.x y ∧ b.tag y = H

def reset (O : Finset G) (a : Frame G) : Frame G :=
  ⟨fun y => if y ∈ O then a.x y else y,a.q,a.tag⟩

def augment (O V E : Finset G) (b : Frame G) (k i : ℕ) :=
  E ∪ large O b k ∪ if i = 6 then V else ∅

lemma freeze_reset (A O : Finset G) (b : Frame G) :
    Freeze A b (reset O b) := by
  constructor
  · intro y _
    by_cases h : y ∈ O
    · exact .inl (by simp [reset,h])
    exact .inr (by simp [reset,h])
  · intro y _
    refine .inr ⟨le_rfl,?_⟩
    by_cases h : y ∈ O
    · exact .inl (by simp [Frame.row,reset,h])
    exact .inr (by simp [Frame.row,Frame.off,reset,h])

omit [AddCommGroup G] in
lemma Ready.reset (h : Ready A V O (below (topNames F E H) H) k H b) (hi : i ≤ 6) :
    let O' := pending O V b H i
    Exceptional A O' (Elimination.reset O' b) (topNames F (augment O V E b k i) H) H := by
  let O' := pending O V b H i
  refine ⟨(filter_subset _ _).trans h.sub,?_,?_⟩
  · intro y hy
    have he := (mem_filter.mp hy).2.2.2
    simpa [Elimination.reset,hy] using he
  intro y hy
  obtain ⟨hy,ho⟩ := mem_sdiff.mp hy
  change y ∉ O' at ho
  have he : (Elimination.reset O' b).x y = y := by simp [Elimination.reset,ho]
  refine ⟨he,?_⟩
  change b.tag y ≤ H ∧ b.q y ∈ topNames F (augment O V E b k i) H (b.tag y)
  rcases h.targets _ hy with hf | ⟨hy',hq,ht,hv⟩
  · unfold below at hf
    split at hf
    · rename_i ht
      refine ⟨ht,?_⟩
      by_cases htop : b.tag y = H
      · rw [htop] at hf ⊢
        simp only [topNames,↓reduceIte] at hf ⊢
        exact union_subset_union (Subset.refl _) (show E ⊆ augment O V E b k i from
          subset_union_left.trans subset_union_left) hf
      simpa [topNames,htop] using hf
    · simp at hf
  rw [ht,hq]
  refine ⟨le_rfl,mem_union_right _ ?_⟩
  simp only [↓reduceIte]
  rcases hv with hv | hbig
  · have hi6 : i = 6 := by
      by_contra hn
      exact ho (mem_filter.mpr ⟨hy',by omega,hv,hq,ht⟩)
    exact mem_union_right _ (by simp [hi6,hv])
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hy',hbig⟩))

omit [AddCommGroup G] in
lemma pending_size (O V : Finset G) (b : Frame G) (H i : ℕ) :
    let O' := pending O V b H i
    (O'.image (reset O' b).x).card ≤ V.card := by
  let O' := pending O V b H i
  apply card_le_card
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  have he := (mem_filter.mp hy).2.2.1
  simpa [reset,hy] using he

lemma phase_before (hr : 81 ≤ r) (hi : i < 6) : r^50 ≤ phase r i := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hpow : 2^i ≤ 32 := Nat.pow_le_pow_right (n:=2) (by decide) (show i ≤ 5 by omega)
  have hu : (3/r)^32 ≤ (3/r)^(2^i) :=
    pow_le_pow_of_le_one (by positivity) ((div_le_iff₀ hr0).mpr (by linarith)) hpow
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ r^98))
  rw [show r^98*(3/r)^32 = 3^32*r^66 by rw [div_pow]; field_simp]
  exact (pow_le_pow_right₀ hr1 (by decide : 50 ≤ 66)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

def allowance (i k : ℕ) (c : ℝ) := (i:ℝ)*k + if i = 6 then c*k else 0

omit [AddCommGroup G] in
lemma augment_size (h : Ready A V O F k H b) (hk : 0 < k) (hn : A.card ≤ k^2)
    (hi : i < 6) (hE : (E.card:ℝ) ≤ allowance i k c)
    (hv : (V.card:ℝ) ≤ max (phase r (i+1)) (r^50)) (hr : 81 ≤ r) (hc : r^50 ≤ c*k) :
    ((augment O V E b k (i+1)).card:ℝ) ≤ allowance (i+1) k c := by
  have hh := (Nat.cast_le (α:=ℝ)).mpr ((card_union_le E (large O b k)).trans
    (Nat.add_le_add_left (large_le b hk hn h.sub) _))
  push_cast at hh
  simp only [allowance,ite_eq_right (show i ≠ 6 by omega)] at hE
  by_cases hi6 : i+1=6
  · have hV : (V.card:ℝ) ≤ c*k :=
      hv.trans (max_le ((hi6 ▸ phase_finish hr).trans hc) hc)
    have hu := (Nat.cast_le (α:=ℝ)).mpr (card_union_le (E ∪ large O b k) V)
    push_cast at hu
    simp only [augment,allowance,ite_eq_left hi6,Nat.cast_add,Nat.cast_one]
    linarith
  simp only [augment,allowance,ite_eq_right hi6,union_empty,Nat.cast_add,Nat.cast_one]
  linarith

lemma Phases.congr {p q : ℕ → ℕ} (h : Phases A P a p i b)
    (he : ∀ t < i, p t = q t) : Phases A P a q i b := by
  induction h with
  | nil => exact .nil
  | @step i b c e h hr hf ih =>
    rw [he _ (by omega)] at hr
    exact .step (ih fun t ht => he t (by omega)) hr hf

def phaseSchedule (r g : ℝ) (u z : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (j : ℕ) :=
  Schedule (phase r j + g) (max (phase r (j+1)) (r^50)) (u j) (z j) (p j) ∧
    (u j 0:ℝ) ≤ phase r j

theorem exceptional_from [Finite G] (h : Exceptional A O a F H)
    (hk : 0 < k) (hn : A.card ≤ k^2) (ha : NoUniqueSums A)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac)
    (hw : ∀ t, F t ⊆ W) (hW : (W.card:ℝ) ≤ g)
    (hr : 81 ≤ r) (hc : r^50 ≤ c*k) (hx : ((O.image a.x).card:ℝ) ≤ 3*r^97)
    (i : ℕ) (hi : i ≤ 6) :
    ∃ (O' P E : Finset G) (b : Frame G) (p : ℕ → ℕ) (u z : ℕ → ℕ → ℕ),
      Exceptional A O' b (topNames F E H) H ∧
      ((O'.image b.x).card:ℝ) ≤ phase r i ∧ (i = 6 → O' = ∅) ∧
      (E.card:ℝ) ≤ allowance i k c ∧ Phases A P a p i b ∧
      (∀ t < i, phaseSchedule r (g+6*k) u z p t) ∧
      P.card ≤ ∑ t ∈ range i, charge p z t := by
  induction i with
  | zero =>
    have hstart := phase_start (show 0 < r by linarith)
    refine ⟨O,∅,∅,a,fun _ => 0,fun _ _ => 0,fun _ _ => 0,?_,hstart.symm ▸ hx,
      by simp,by simp [allowance],.nil,fun _ ht => (Nat.not_lt_zero _ ht).elim,by simp⟩
    rw [show topNames F ∅ H = F by funext t; simp [topNames]]
    exact h
  | succ i ih =>
    obtain ⟨U,P,E,b,p,u,z,hb,hx',_,hE,hph,hsch,hcost⟩ := ih (by omega)
    have hi' : i < 6 := by omega
    let N := U.image b.x ∪ (W ∪ E)
    have hs : Stage A (openedSmall U b k) U N (b.state A).stored b := by
      apply (hb.ready k).stage (fun y hy => mem_union_left _ (mem_image_of_mem _ hy))
      intro y hy ho
      apply mem_union_right
      have he := (hb.fixed y (mem_sdiff.mpr ⟨hy,ho⟩)).2.2
      exact union_subset_union (hw _) (show (if b.tag y = H then E else ∅) ⊆ E by
        split <;> simp) he
    have hg : 0 ≤ g := (Nat.cast_nonneg _).trans hW
    have hN : (N.card:ℝ) ≤ phase r i + (g+6*k) := by
      have h₁ := (Nat.cast_le (α:=ℝ)).mpr ((card_union_le (U.image b.x) (W ∪ E)).trans
        (Nat.add_le_add_left (card_union_le W E) _))
      push_cast at h₁
      simp only [allowance,ite_eq_right (show i ≠ 6 by omega)] at hE
      have ht := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ 6 by exact_mod_cast hi'.le)
        (Nat.cast_nonneg (α:=ℝ) k)
      unfold N
      linarith
    have hV : ((openedSmall U b k).card:ℝ) ≤ phase r i :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans hx'
    have hB : 2 ≤ max (phase r (i+1)) (r^50) := by
      refine le_trans ?_ (le_max_right _ _)
      exact le_trans (by linarith : (2:ℝ) ≤ r)
        (le_self_pow₀ (by linarith) (by decide))
    obtain ⟨V,b',P',n,u₀,z₀,hb',_,hrt,hsc,he,hv,hm⟩ := (hb.ready k).iterate hs ha hp
      (hV.trans (le_add_of_nonneg_right (by positivity))) hN hB
    let p' := Function.update p i n
    let u' := Function.update u i u₀
    let z' := Function.update z i z₀
    let O' := pending U V b' H (i+1)
    have hnew : Phases A P a p' i b :=
      hph.congr fun t ht => by simp [p',show t ≠ i by omega]
    have hrun : Rounds A (P ∪ P') (b.state A).stored b (p' i) b' := by
      simpa [p'] using hrt.mono (show P' ⊆ P ∪ P' from subset_union_right)
    have ho (he : i+1=6) : O' = ∅ := by simp [O',pending,he]
    refine ⟨O',P ∪ P',augment U V E b' k (i+1),reset O' b',p',u',z',hb'.reset hi,?_,ho,
      augment_size hb' hk hn hi' hE hv hr hc,
      .step (hnew.mono subset_union_left) hrun (freeze_reset _ _ _),?_,?_⟩
    · by_cases he : i+1=6
      · rw [ho he,image_empty,card_empty,Nat.cast_zero]
        have hr' : 0 < r := by linarith
        unfold phase
        positivity
      exact (Nat.cast_le.mpr (pending_size U V b' H (i+1))).trans
        (hv.trans (max_le le_rfl (phase_before hr (by omega))))
    · intro t ht
      unfold phaseSchedule
      by_cases het : t = i
      · subst t
        simp only [p',u',z',Function.update_self]
        exact ⟨hsc,he.symm ▸ hV⟩
      simpa [phaseSchedule,p',u',z',het] using hsch t (by omega)
    · rw [sum_range_succ]
      have htail : ∑ t ∈ range i, charge p' z' t = ∑ t ∈ range i, charge p z t := by
        apply sum_congr rfl
        intro t ht
        have hne := (mem_range.mp ht).ne
        simp [charge,p',z',hne]
      rw [htail]
      refine (card_union_le P P').trans (Nat.add_le_add hcost ?_)
      simpa [charge,p',z'] using hm

end
end Green27.Elimination
