import Green27.GroupingStage

/-! The offsets created by grouping fit the deferred alphabet with
thirteen ordinary terms and sixty-four differences per level. -/

open Finset Real
open scoped Pointwise
noncomputable section

namespace Green27.Grouping
open Green27.Walk Green27.Preparation Green27.Elimination

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
  {E M T : Finset G} {a : Alphabet G} {k r : ℕ}

lemma sums_zero (a : Alphabet G) (r : ℕ) :
    0 ∈ a.sums 13 (external 64 r) (frozen 64 r) :=
  Alphabet.enlarge (Alphabet.marks a 0) (Nat.zero_le _) (Nat.zero_le _)
    (fun _ => Nat.zero_le _) (by simp)

private lemma higher_bound (a : Alphabet G) (k : ℕ) :
    higher a.s (fun i => a.F i + a.B i) k ⊆ a.sums 0 0 (frozen 4 (k+1)) := by
  simp only [Alphabet.sums,zero_smul,zero_add,higher,sum_filter]
  refine sum_inclusion ?_
  intro i _
  by_cases h : k ≤ i <;> simp [h,frozen]

private lemma higher_single (a : Alphabet G) (hk : k ∈ a.s) :
    4 • a.B k ⊆ higher a.s (fun i => a.F i + a.B i) k := by
  let f := fun i => (4:ℕ) • (a.F i + a.B i)
  have hz : ∀ s ⊆ a.s, (0:G) ∈ ∑ i ∈ s, f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro hs
      rw [sum_insert hi]
      have hm := hs (mem_insert_self _ _)
      have h0 : (0:G) ∈ f i :=
        zero_mem_nsmul (by simpa using add_mem_add (a.hf i hm) (a.hb i hm))
      simpa using add_mem_add h0 (ih (fun _ h => hs (mem_insert_of_mem h)))
  let s := a.s.filter (k ≤ ·)
  have hks : k ∈ s := mem_filter.mpr ⟨hk,le_rfl⟩
  change 4 • a.B k ⊆ ∑ i ∈ s, f i
  rw [← add_sum_erase s f hks]
  refine (nsmul_subset_nsmul_left (n:=4) (subset_add_right (a.B k) (a.hf k hk))).trans ?_
  exact subset_add_left _ (hz _ ((erase_subset _ _).trans (filter_subset _ _)))

lemma offsets_bound (hk : k ∈ a.s) (he : E ⊆ a.P) (hm : signed M ⊆ a.P)
    (hr : r ≤ k+1) :
    offsets E M a.s a.F a.B k ⊆ a.sums 12 0 (frozen 64 r) := by
  have hhigh : higher a.s a.F k ⊆ a.sums 0 0 (frozen 4 (k+1)) := by
    apply le_trans _ (higher_bound a k)
    apply sum_inclusion
    intro j hj
    exact nsmul_subset_nsmul_left (subset_add_left _ (a.hb j (mem_filter.mp hj).1))
  have hsmall : ∀ j, frozen 4 (k+1) j ≤ frozen 64 r j := by
    intro j
    unfold frozen
    split_ifs <;> omega
  apply union_subset
  · apply union_subset
    · exact Alphabet.enlarge hhigh (by decide) le_rfl hsmall
    · have h₁ : E ⊆ a.sums 1 0 (fun _ => 0) :=
        he.trans ((one_nsmul _).symm.le.trans (Alphabet.marks _ _))
      have h₂ : 2 • signed M ⊆ a.sums 2 0 (fun _ => 0) :=
        (nsmul_subset_nsmul_left hm).trans (Alphabet.marks _ _)
      have h₃ := Alphabet.combine (Alphabet.combine h₁ h₂) (Alphabet.copies hhigh 4)
      refine Alphabet.enlarge (Alphabet.copies h₃ 4) (by decide) (by decide) ?_
      intro j
      unfold frozen
      split_ifs <;> omega
  · exact Alphabet.enlarge ((higher_single a hk).trans (higher_bound a k)) (by decide) le_rfl hsmall

lemma offsets_neg {s : Finset ℕ} {F B : ℕ → Finset G}
    (he : -E = E) (hf : ∀ j, -F j = F j) (hb : ∀ j, -B j = B j) :
    -offsets E M s F B k = offsets E M s F B k := by
  have neg_union (A B : Finset G) : -(A ∪ B) = -A ∪ -B := by
    ext z
    simp only [mem_union,mem_neg]
    aesop
  rw [offsets,neg_union,neg_union,← neg_nsmul,← neg_nsmul,hb,
    allowance_neg he (symm_higher _ _ _ hf),symm_higher _ _ _ hf]

variable {d : First A} {t J : ℕ} {B : ℕ → Finset G} {X : Finset G}

/-- A record for a nonexceptional label before the exceptional blocks
are processed. Its index is either zero or one more than a dyadic level. -/
def Record (d : First A) (t J : ℕ) (X M : Finset G) (B : ℕ → Finset G)
    (z b : G) (w : ℕ) : Prop :=
  (w = 0 ∧ b = 0 ∧ z ∈ X) ∨
    ∃ k ∈ Ico J (topLevel A.card t), w = k+1 ∧
      z-b ∈ offsets (early d) M (Ico J (topLevel A.card t)) (original d t) B k

lemma first_offset (d : First A) {u : G} (hu : u ∈ A) :
    u - (d.p.f u).val ∈ early d ∧ -(u - (d.p.f u).val) ∈ early d := by
  have h : errors d.p.P d.p.r ⊆ early d :=
    (one_nsmul _).symm.le.trans (nsmul_subset_nsmul (Subset.refl _)
      (errors_zero d.p.zero _) (by decide))
  have he := h (d.p.offset u hu)
  exact ⟨he,(early_neg d) ▸ neg_mem_neg he⟩

lemma record_cost {u b : G} {w : ℕ} (hu : u ∈ A)
    (h : Record d t J X M B (d.p.f u).val b w) (hr : r ≤ w)
    (hb : ∀ i, -B i = B i) (hz : ∀ i, 0 ∈ B i) (ht : 0 ∈ T) (hm : signed M ⊆ T) :
    let a := alphabet d t J B X T hz ht
    u - b ∈ a.sums 13 (external 64 r) (frozen 64 r) ∧
      -(u - b) ∈ a.sums 13 (external 64 r) (frozen 64 r) := by
  intro a
  have he : early d ⊆ a.P := subset_add_left _ ht
  have hf : signed M ⊆ a.P := hm.trans (subset_add_right _ (early_zero d))
  have h₀ : early d ⊆ a.sums 1 0 (fun _ => 0) :=
    he.trans ((one_nsmul _).symm.le.trans (Alphabet.marks _ _))
  have hc : ∃ V, V ⊆ a.sums 12 (external 64 r) (frozen 64 r) ∧
      (d.p.f u).val-b ∈ V ∧ -((d.p.f u).val-b) ∈ V := by
    rcases h with ⟨rfl,rfl,hx⟩|⟨k,hk,rfl,ho⟩
    · have hr' : r = 0 := by omega
      subst r
      have hv : a.X ⊆ a.sums 0 1 (fun _ => 0) := by simp [Alphabet.sums]
      refine ⟨a.X,Alphabet.enlarge hv (by decide) (by unfold external; norm_num)
        (fun _ => Nat.zero_le _),?_⟩
      rw [sub_zero]
      exact ⟨mem_insert_of_mem (mem_union_left _ hx),
        mem_insert_of_mem (mem_union_right _ (neg_mem_neg hx))⟩
    · have hneg : ∀ i, -(original d t i) = original d t i := fun _ => signed_neg _
      have hs := offsets_bound (a:=a) hk he hf hr
      refine ⟨_,Alphabet.enlarge hs le_rfl (Nat.zero_le _) (fun _ => le_rfl),ho,?_⟩
      exact offsets_neg (early_neg d) hneg hb ▸ neg_mem_neg ho
  obtain ⟨V,hV,h₁,h₂⟩ := hc
  have hle := Alphabet.enlarge (Alphabet.combine h₀ hV) (by decide : 1+12 ≤ 13)
    (Nat.zero_add _).le (fun j => (Nat.zero_add _).le)
  obtain ⟨hx,hy⟩ := first_offset d hu
  constructor
  · rw [← sub_add_sub_cancel u (d.p.f u).val b]
    exact hle (add_mem_add hx h₁)
  · rw [← sub_add_sub_cancel u (d.p.f u).val b,neg_add]
    exact hle (add_mem_add hy h₂)

end Green27.Grouping
