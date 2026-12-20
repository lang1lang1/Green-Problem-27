import Green27.GroupingSample

/-! Cancelling a common retained representative after sampling. -/

open Finset Real
open scoped Pointwise

namespace Green27.Grouping
open Green27.Walk

variable {L P : Type*} [DecidableEq L] [DecidableEq P]
  {I R J T : Finset L} {i : L} {g : L → P} {q : P → ℕ} {B : P → Finset L}
  {table : Table L} {d K : ℕ} {D Δ : ℝ} {S : Finset P}
  {G : Type*} [AddCommGroup G] [DecidableEq G] {x : L → G} {y : P → L}
  {F : ℕ → Finset G} {s : Finset ℕ} {E H M : Finset G}

def anchor (x : L → G) (y : P → L) (g : L → P) (table : Table L)
    (i : L) (p : Option Bool) (j : L) : G :=
  match p with
  | none => -x (y (g j))
  | some b => x (y (g (table i j b)))

def allowance (E M H : Finset G) : Finset G := E + 2 • signed M + 4 • H

omit [DecidableEq P] [DecidableEq L] in
private lemma marked_row {j : L} {p : Option Bool}
    (he : x i + x j - (x (table i j true) + x (table i j false)) ∈ E)
    (hj : x j - x (y (g j)) ∈ H)
    (hu : x (table i j true) - x (y (g (table i j true))) ∈ H)
    (hv : x (table i j false) - x (y (g (table i j false))) ∈ H)
    (hs : -H = H)
    (h₁ : x (y (g (testLeft table i p j))) ∈ M)
    (h₂ : x (y (g (testRight table i p j))) ∈ M) :
    x i - anchor x y g table i p j ∈ E + 2 • signed M + 3 • H := by
  have hj' : -(x j - x (y (g j))) ∈ H := hs ▸ neg_mem_neg hj
  have hpos (a : G) (ha : a ∈ M) : a ∈ signed M :=
    mem_insert_of_mem (mem_union_left _ ha)
  have hneg (a : G) (ha : a ∈ M) : -a ∈ signed M :=
    mem_insert_of_mem (mem_union_right _ (neg_mem_neg ha))
  rw [two_nsmul,three_nsmul]
  have hh := add_mem_add (add_mem_add hu hv) hj'
  cases p with
  | none =>
    have ht := add_mem_add (add_mem_add he (add_mem_add (hpos _ h₁) (hpos _ h₂))) hh
    simp only [anchor,testLeft,testRight] at ht ⊢
    convert ht using 1 <;> abel
  | some b =>
    have ht := add_mem_add (add_mem_add he (add_mem_add (hneg _ h₁) (hpos _ h₂))) hh
    cases b <;> simp only [anchor,testLeft,testRight,Bool.not_false,Bool.not_true] at ht ⊢
    · convert ht using 1 <;> abel
    · convert ht using 1 <;> abel

variable [Fintype P]

lemma Trimmed.marked (h : Trimmed I R table g Δ d i J)
    (ht : TableBounds I x table E) (hg : ∀ a ∈ I \ R, a ∈ B (g a))
    (fam : Family x s F I.card D q B y) (hz : ∀ k, 0 ∈ F k)
    {j : L} {p : Option Bool} {k : ℕ} (hj : j ∈ J)
    (hs : -higher s F k = higher s F k)
    (h₀ : k ≤ q (g (keep table i p j)))
    (hl : k ≤ q (g (testLeft table i p j))) (hr : k ≤ q (g (testRight table i p j)))
    (h₁ : g (testLeft table i p j) ∈ S) (h₂ : g (testRight table i p j) ∈ S) :
    x i - anchor x y g table i p j ∈
      E + 2 • signed (S.image (x ∘ y)) + 3 • higher s F k := by
  have ha : k ≤ q (g j) ∧ k ≤ q (g (table i j true)) ∧ k ≤ q (g (table i j false)) := by
    rcases p with _|b
    · exact ⟨h₀,hl,hr⟩
    · cases b
      · exact ⟨hl,hr,h₀⟩
      · exact ⟨hl,h₀,hr⟩
  exact marked_row (ht.equation i h.usable.input j (h.usable.subset hj))
    (fam.higher_offsets hz ha.1 (hg _ (h.subset hj)))
    (fam.higher_offsets hz ha.2.1 (hg _ (h.grouped j hj true)))
    (fam.higher_offsets hz ha.2.2 (hg _ (h.grouped j hj false)))
    hs (mem_image_of_mem (x ∘ y) h₁) (mem_image_of_mem (x ∘ y) h₂)

omit [DecidableEq L] [DecidableEq P] [Fintype P] in
lemma extend_offset {a b c : G} (h : a - b ∈ E + 2 • signed M + 3 • H)
    (hc : b - c ∈ H) : a - c ∈ allowance E M H := by
  have he : allowance E M H = E + 2 • signed M + 3 • H + H := by
    rw [allowance,show 4 = 3+1 by decide,add_nsmul,one_nsmul,← add_assoc]
  rw [he]
  simpa using add_mem_add h hc

noncomputable def levelNames (x : L → G) (y : P → L) (q : P → ℕ) (k : ℕ) : Finset G :=
  signed ((univ.filter (fun a => q a = k)).image (x ∘ y))

lemma RareHit.offset (h : RareHit table g q i J S)
    (hu : Trimmed I R table g Δ d i J)
    (ht : TableBounds I x table E) (hg : ∀ a ∈ I \ R, a ∈ B (g a))
    (fam : Family x s F I.card D q B y) (hz : ∀ k, 0 ∈ F k)
    (hs : ∀ k, -F k = F k) :
    ∃ k ∈ s, ∃ z ∈ levelNames x y q k,
      x i - z ∈ allowance E (S.image (x ∘ y)) (higher s F k) := by
  obtain ⟨p,j,hj,⟨hl,hr⟩,h₁,h₂⟩ := h
  let a := g (keep table i p j)
  have hmem : x (y a) ∈ (univ.filter (fun b => q b = q a)).image (x ∘ y) :=
    mem_image_of_mem (x ∘ y) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  refine ⟨q a,fam.level a,anchor x y g table i p j,?_,extend_offset
    (hu.marked ht hg fam hz hj (symm_higher _ _ _ hs) le_rfl hl hr h₁ h₂)
    (by rw [sub_self]; exact zero_higher _ _ _ hz)⟩
  cases p
  · exact mem_insert_of_mem (mem_union_right _ (neg_mem_neg hmem))
  · exact mem_insert_of_mem (mem_union_left _ hmem)

lemma FrequentHit.offset (h : FrequentHit I table g i J S)
    (hu : Trimmed I R table g Δ d i J) (hp : 0 < Δ)
    (ht : TableBounds I x table E) (hg : ∀ a ∈ I \ R, a ∈ B (g a))
    (fam : Family x s F I.card D q B y) (hz : ∀ k, 0 ∈ F k)
    (hs : ∀ k, -F k = F k) {lo : ℕ} (hl : ∀ k ∈ s, lo ≤ k) :
    ∃ N : Finset L, I.card / (30*Δ) ≤ (N.card:ℝ) ∧
      ∀ a ∈ N, x i - x a ∈ allowance E (S.image (x ∘ y)) (higher s F lo) := by
  obtain ⟨b,A,ha,hm,hf⟩ := h
  let f := fun j => table i j (b j)
  let N := A.image f
  refine ⟨N,?_,?_⟩
  · have he : (A.card:ℝ) ≤ N.card * Δ := by
      have hc : A.card = ∑ a ∈ N, (A.filter (fun j => f j = a)).card :=
        by rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem
          (fun j hj => mem_image_of_mem f hj)]
      rw [hc,Nat.cast_sum]
      have hdeg (a : L) : ((A.filter (fun j => f j = a)).card:ℝ) ≤ Δ := by
        refine (Nat.cast_le.mpr (card_le_card ?_)).trans ((hu.usable.mono ha).degree hp.le a)
        intro j hj
        obtain ⟨hj,he⟩ := mem_filter.mp hj
        refine mem_filter.mpr ⟨hj,?_⟩
        unfold f at he
        cases hbj : b j
        · exact Or.inr (by rwa [hbj] at he)
        · exact Or.inl (by rwa [hbj] at he)
      simpa using sum_le_card_nsmul N (fun a => ((A.filter (fun j => f j = a)).card:ℝ))
        Δ (fun a _ => hdeg a)
    rw [div_le_iff₀ (by positivity)]
    have hreal : (I.card:ℝ) ≤ 30*A.card := by exact_mod_cast hm
    linarith only [hreal,he]
  · intro a ha'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha'
    obtain ⟨l,hl',he,h₁,h₂⟩ := hf j hj
    have hq (u : L) : lo ≤ q (g u) := hl _ (fam.level _)
    have hsym := symm_higher s F lo hs
    have heq := hu.marked (S:=S) (p:=some (b l)) ht hg fam hz (ha hl') hsym
      (hq _) (hq _) (hq _) h₁ h₂
    simp only [anchor,he] at heq
    apply extend_offset heq
    have hu' := fam.higher_offsets hz (hq (f j)) (hg _ (hu.grouped j (ha hj) (b j)))
    rw [← neg_sub,← hsym]
    exact neg_mem_neg hu'

end Green27.Grouping
