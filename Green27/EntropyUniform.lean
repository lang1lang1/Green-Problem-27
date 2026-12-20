import Green27.EntropyExperiment
import Green27.EntropyDispersed

/-! Independent sampling of the input subset and of the output permutation. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy
namespace Draw

variable {C D B T α β V : Type*} [Fintype C] [Fintype D] [Fintype B] [Fintype T]
  [Nonempty C] [Nonempty D] [Nonempty B] [Nonempty T]
  [DecidableEq α] [DecidableEq β]

/-- At fixed input and output, the sample digit runs once through the sample space. -/
lemma uniform_sample (Z : (C × D × B) × T → α) (W : (C × D × B) × T → β)
    (S : α → Finset β) (hz : ∀ c d d' b t, Z ((c,d,b),t) = Z ((c,d',b),t))
    (hw : ∀ c b t, ∀ d, W ((c,d,b),t) ∈ S (Z ((c,d,b),t)))
    (hi : ∀ c b t, Function.Injective (fun d => W ((c,d,b),t)))
    (hc : ∀ ω, (S (Z ω)).card = Fintype.card D) :
    UniformGiven (Walk.Law.flat _) Z W S := by
  constructor
  · intro v hv
    obtain ⟨⟨⟨c,d,b⟩,t⟩,-,rfl⟩ := mem_image.mp hv
    exact ⟨_,hw c b t d⟩
  intro v hv w
  let P := Walk.Law.flat ((C × D × B) × T)
  let d₀ := Classical.arbitrary D
  have count (c : C) (b : B) (t : T) :
      (∑ d, if pair Z W ((c,d,b),t) = (v,w) then P.p ((c,d,b),t) else 0) =
        (∑ d, if Z ((c,d,b),t) = v then P.p ((c,d,b),t) else 0) *
          (if w ∈ S v then 1/((S v).card:ℝ) else 0) := by
    let f (d : D) := W ((c,d,b),t)
    have h (d) := hz c d d₀ b t
    by_cases he : Z ((c,d₀,b),t) = v
    · subst v
      have him : univ.image f = S (Z ((c,d₀,b),t)) := by
        apply eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨d,-,rfl⟩ := mem_image.mp hy
          rw [← h d]
          exact hw c b t d
        · rw [card_image_of_injective _ (hi c b t),card_univ,hc]
      have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      simp only [P,Walk.Law.flat,pair,Prod.mk.injEq,h,true_and,ite_true,sum_const,
        nsmul_eq_mul,card_univ,hc]
      by_cases hm : w ∈ S (Z ((c,d₀,b),t))
      · obtain ⟨d,-,hd'⟩ := mem_image.mp (him.symm ▸ hm)
        have eq (d' : D) : W ((c,d',b),t) = w ↔ d' = d := by
          rw [← hd']
          exact (hi c b t).eq_iff
        simp only [eq,ite_eq_left hm,sum_ite_eq',mem_univ,ite_true]
        field_simp
      · have hn (d : D) : W ((c,d,b),t) ≠ w := by
          intro e
          apply hm
          rw [← e,← h d]
          exact hw c b t d
        simp [hn,hm]
    · simp [pair,h,he]
  have hs := sum_congr (s₁ := (univ : Finset C)) rfl fun c _ =>
    sum_congr (s₁ := (univ : Finset B)) rfl fun b _ =>
      sum_congr (s₁ := (univ : Finset T)) rfl fun t _ => count c b t
  simp only [← sum_mul] at hs
  simp only [mass,sum_filter,Fintype.sum_prod_type]
  simp_rw [sum_comm (s := (univ : Finset D)) (t := (univ : Finset B)),
    sum_comm (s := (univ : Finset D)) (t := (univ : Finset T))]
  rw [hs]
  split <;> simp [div_eq_mul_inv,P]

lemma uniform_base (f : B → α) (hf : Function.Injective f) (b : B) :
    mass (Walk.Law.flat ((C × D × B) × T)) (fun ω => f ω.1.2.2) (f b) =
      (Fintype.card B : ℝ)⁻¹ := by
  rw [mass,sum_filter]
  simp only [Walk.Law.flat,Fintype.sum_prod_type,hf.eq_iff,
    Fintype.card_prod,Nat.cast_mul]
  simp_rw [sum_comm (s := (univ : Finset B)) (t := (univ : Finset T))]
  simp only [sum_ite_eq',mem_univ,ite_true,sum_const,nsmul_eq_mul,card_univ]
  field_simp

variable {n h : ℕ} [NeZero h] [DecidableEq V]

lemma joint (U : ℕ → Sample B n h → V) (hu : Adapted U) (X : B → α)
    (x : α) (i j : Fin n) (hne : i ≠ j) (u v : V) :
    ∑ ω : Sample B n h with X ω.1 = x,
      (if U i.val ω = u ∧ U j.val ω = v then (Walk.Law.flat _).p ω else 0) ≤
      mass (Walk.Law.flat (Sample B n h)) (fun ω => X ω.1) x * (1/(h:ℝ))^2 := by
  let E := univ.filter fun ω : Sample B n h => X ω.1 = x
  have hs := sequential hu E (fun ω hω ω' hb =>
    mem_filter.mpr ⟨mem_univ _,(congrArg X hb.symm).trans (mem_filter.mp hω).2⟩)
  let S : Finset ℕ := {i.val,j.val}
  let F := E.filter fun ω => U i.val ω = u ∧ U j.val ω = v
  have hq : 0 < 1/(h:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos h))
  rw [← sum_filter,mul_comm]
  rcases F.eq_empty_or_nonempty with hem | ⟨ω₀,hω₀⟩
  · change ∑ ω ∈ F, _ ≤ _
    rw [hem,sum_empty]
    exact mul_nonneg (sq_nonneg _) (mass_nonneg _ _ _)
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hω₀).2
  have hsub : F ⊆ cylinder E U S ω₀ := by
    intro ω hω
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hω
    refine mem_filter.mpr ⟨hm,fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl | he
    · exact ha.trans h₁.symm
    · rw [mem_singleton.mp he]
      exact hb.trans h₂.symm
  have hcard : S.card = 2 := by simp [S,Fin.val_ne_of_ne hne]
  have hle := hs.cylinder_bound hq.le S (by simp [S,insert_subset_iff]) ω₀
  rw [hcard] at hle
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => (Walk.Law.flat _).positive ω |>.le)).trans hle

lemma joint_record [DecidableEq C] (U : ℕ → Sample (C × B) n h → V) (hu : Adapted U) (X : B → α)
    (ω₀ : Sample (C × B) n h) :
    let Z := fun ω : Sample (C × B) n h => X ω.1.2
    let J := fun ω (i : Fin n) => U i.val ω
    let π := fun ω : Sample (C × B) n h => ω.1.1
    mass (Walk.Law.flat _) (pair Z (pair J π)) (Z ω₀,(J ω₀,π ω₀)) ≤
      mass (Walk.Law.flat _) Z (Z ω₀) / ((Fintype.card C:ℝ)*h^n) := by
  intro Z J π
  let P := Walk.Law.flat (Sample (C × B) n h)
  let F := univ.filter fun ω => (Z ω,π ω) = (Z ω₀,π ω₀)
  have hs := sequential hu F (by
    intro ω hω ω' he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (X ω'.1.2,ω'.1.1) = _
    rw [← he]
    exact (mem_filter.mp hω).2)
  have hq : 0 < 1/(h:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos h))
  have hle := hs.cylinder_bound hq.le _ (Subset.refl (range n)) ω₀
  rw [card_range] at hle
  have hπ : ∑ ω ∈ F, P.p ω ≤ mass P Z (Z ω₀) / Fintype.card C :=
    Path.noise_atom Z id Function.injective_id (by intros; rfl) ω₀
  have hz := hle.trans (mul_le_mul_of_nonneg_left hπ (pow_nonneg hq.le _))
  rw [one_div,inv_pow,inv_mul_eq_div,div_div] at hz
  apply le_trans _ hz
  apply sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => (P.positive ω).le)
  intro ω hω
  obtain ⟨ha,hb⟩ := Prod.mk.inj (mem_filter.mp hω).2
  obtain ⟨hj,hc⟩ := Prod.mk.inj hb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Prod.ext ha hc⟩,
    fun i hi => congrFun hj ⟨i,mem_range.mp hi⟩⟩

end Draw

end Green27.Entropy
