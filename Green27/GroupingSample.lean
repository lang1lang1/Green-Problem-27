import Green27.GroupingTests

/-! One set of marks for all the inputs with two grouped outputs. -/

open Finset Real

namespace Green27.Grouping
open Green27.Walk Green27.Sampling

variable {L P : Type*} [DecidableEq L] [DecidableEq P]
  {I R J T : Finset L} {i : L} {g : L → P} {q : P → ℕ} {B : P → Finset L}
  {table : Table L} {d K : ℕ} {Δ : ℝ}

def RareHit (table : Table L) (g : L → P) (q : P → ℕ) (i : L)
    (J : Finset L) (S : Finset P) : Prop :=
  ∃ p j, j ∈ J ∧ Least table g q i p j ∧
    g (testLeft table i p j) ∈ S ∧ g (testRight table i p j) ∈ S

def FrequentHit (I : Finset L) (table : Table L) (g : L → P) (i : L)
    (J : Finset L) (S : Finset P) : Prop :=
  ∃ (b : L → Bool) (A : Finset L), A ⊆ J ∧ I.card ≤ 30*A.card ∧
    ∀ j ∈ A, ∃ l ∈ A, g (table i l (b l)) = g (table i j (b j)) ∧
      g l ∈ S ∧ g (table i l (!b l)) ∈ S

omit [DecidableEq L] in
private lemma tests_for_row (h : RareTest table g q d i J ∨ FrequentTest I table g d i J) :
    ∃ (D : Finset (Option P)) (Z : Option P → Graph L P P),
      (∀ p ∈ D, (Z p).Regular (d:ℝ)⁻¹ 160 160) ∧
      ∀ S : Finset P,
      (∀ p ∈ D, ∃ j ∈ (Z p).edges, (Z p).left j ∈ S ∧ (Z p).right j ∈ S) →
        RareHit table g q i J S ∨ FrequentHit I table g i J S := by
  rcases h with ⟨p,A,ha,hl,hg⟩ | ⟨b,A,ha,hs,hg⟩
  · refine ⟨{none},fun _ => tests A (g ∘ testLeft table i p) (g ∘ testRight table i p),
      fun _ _ => hg,?_⟩
    intro S hh
    obtain ⟨j,hj,h₁,h₂⟩ := hh none (mem_singleton_self _)
    exact Or.inl ⟨p,j,ha hj,hl j hj,h₁,h₂⟩
  · let f := fun j => g (table i j (b j))
    let Z := fun p => tests (A.filter (fun j => f j = p)) g (fun j => g (table i j (!b j)))
    refine ⟨(A.image f).image some,fun p => p.elim (tests ∅ g g) Z,?_,?_⟩
    · intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact hg a ha
    · intro S hh
      refine Or.inr ⟨b,A,ha,hs,?_⟩
      intro j hj
      obtain ⟨l,hl,h₁,h₂⟩ := hh (some (f j))
        (mem_image_of_mem some (mem_image_of_mem f hj))
      exact ⟨l,(mem_filter.mp hl).1,(mem_filter.mp hl).2,h₁,h₂⟩

variable [Fintype P]

noncomputable def markBudget (t p d : ℕ) : ℝ :=
  4*(481*log (2*t*(p+1)+2)+1)*((d:ℝ)⁻¹*p)

omit [DecidableEq L] in
private lemma joint_sample {D : L → Finset (Option P)} {Z : L → Option P → Graph L P P}
    (hd : 0 < d)
    (h : ∀ i ∈ T, ∀ p ∈ D i, (Z i p).Regular (d:ℝ)⁻¹ 160 160) :
    ∃ S : Finset P, (S.card:ℝ) ≤ markBudget T.card (Fintype.card P) d ∧
      ∀ i ∈ T, ∀ p ∈ D i, ∃ j ∈ (Z i p).edges, (Z i p).left j ∈ S ∧ (Z i p).right j ∈ S := by
  classical
  let A := (T ×ˢ (univ : Finset (Option P))).filter fun a => a.2 ∈ D a.1
  let F := fun a : L × Option P => Z a.1 a.2
  have hr : ∀ a ∈ A, (F a).Regular (d:ℝ)⁻¹ 160 160 := by
    intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    exact h _ (mem_product.mp ha).1 _ hp
  obtain ⟨M,hm,hit⟩ := simultaneous_log F A hr (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d from hd))) (by norm_num) (by norm_num)
  let f : P ⊕ P → P := Sum.elim id id
  refine ⟨M.image f,?_,?_⟩
  · have hc : A.card ≤ T.card * (Fintype.card P+1) := by
      apply le_trans (card_le_card (filter_subset _ _))
      rw [card_product,card_univ,Fintype.card_option]
    have hlog : log (2*A.card+2) ≤ log (2*T.card*(Fintype.card P+1)+2) := by
      apply log_le_log (by positivity)
      have he : (A.card:ℝ) ≤ T.card * (Fintype.card P+1:ℝ) := by exact_mod_cast hc
      linarith only [he]
    refine (Nat.cast_le.mpr card_image_le).trans (hm.trans ?_)
    rw [Fintype.card_sum,Nat.cast_add]
    unfold markBudget
    convert mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ 481 by norm_num)) 1)
      (by positivity : 0 ≤ 4*((d:ℝ)⁻¹ * Fintype.card P)) using 1 <;> ring
  · intro i hi p hp
    obtain ⟨j,hj,he⟩ := hit (i,p) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_univ _⟩,hp⟩)
    exact ⟨j,hj,mem_image_of_mem f (he (mem_insert_self _ _)),
      mem_image_of_mem f (he (mem_insert_of_mem (mem_singleton_self _)))⟩

/-- The selected graphs may differ from row to row. All incidences are
bounded in the original table, before discarding any partners. -/
theorem common_sample (hd : 0 < d) (hm : 0 < I.card)
    (hg : ∀ a ∈ I \ R, a ∈ B (g a)) (hb : ∀ a, (B a).card ≤ K)
    (hk : K*d^3 ≤ I.card) (ht : ∀ i ∈ T, i ∈ R ∧ Both I (I \ R) table Δ i)
    (hn : ¬∃ i J S, Pool I R table B (d^2) i J S) (q : P → ℕ) :
    ∃ S : Finset P, (S.card:ℝ) ≤ markBudget T.card (Fintype.card P) d ∧
      ∀ i ∈ T, ∃ J, Trimmed I R table g Δ (d^2) i J ∧
        (RareHit table g q i J S ∨ FrequentHit I table g i J S) := by
  classical
  have h : ∀ i ∈ T, ∃ J, Trimmed I R table g Δ (d^2) i J ∧
      (RareTest table g q d i J ∨ FrequentTest I table g d i J) := by
    intro i hi
    obtain ⟨hr,h₁⟩ := ht i hi
    obtain ⟨J,hJ⟩ := h₁.trim hr hm hg hn
    refine ⟨J,hJ,hJ.alternatives hd hm ?_ q⟩
    intro a
    refine (Nat.mul_le_mul_right _ ((card_le_card ?_).trans (hb a))).trans hk
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact he ▸ hg j (hJ.subset hj)
  choose! J hJ hh using h
  have hh' := fun i hi => tests_for_row (hh i hi)
  have : Nonempty (Graph L P P) := ⟨tests ∅ g g⟩
  choose! D Z hZ hhit using hh'
  obtain ⟨S,hs,h₁⟩ := joint_sample hd hZ
  exact ⟨S,hs,fun i hi => ⟨J i,hJ i hi,hhit i hi S (h₁ i hi)⟩⟩

end Green27.Grouping
