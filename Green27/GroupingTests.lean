import Green27.GroupingPool
import Green27.Sampling

/-! Bipartite tests for the two cases with grouped outputs. -/

open Finset Real

namespace Green27.Grouping
open Green27.Walk Green27.Sampling

variable {L P : Type*} [DecidableEq P] {I R J A : Finset L} {i : L}
  {g : L → P} {q : P → ℕ} {B : P → Finset L}
  {table : Table L} {d m K : ℕ} {Δ : ℝ}

def tests (A : Finset L) (u v : L → P) : Graph L P P := ⟨A,u,v⟩

def Good (d : ℕ) (A : Finset L) (u v : L → P) : Prop :=
  (tests A u v).Regular (d:ℝ)⁻¹ 160 160

omit [DecidableEq P] in
private lemma degree_bound {k a b : ℕ} (hd : 0 < d)
    (h : b*d^k ≤ 160*a) : (b:ℝ) ≤ 160 * (d:ℝ)⁻¹^k * a := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [inv_pow,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem good_of_counts {u v : L → P} (hd : 0 < d) (hm : 0 < m)
    (hs : m ≤ 160*A.card)
    (hl : ∀ p, (A.filter (fun j => u j = p)).card * d ≤ m)
    (hr : ∀ p, (A.filter (fun j => v j = p)).card * d ≤ m)
    (hp : ∀ p r, (A.filter (fun j => u j = p ∧ v j = r)).card * d^2 ≤ m) :
    Good d A u v := by
  refine ⟨card_pos.mp (by change 0 < A.card; omega),?_,?_,?_⟩
  · intro p
    simpa only [tests,pow_one] using! degree_bound (k:=1) hd
      (by simpa only [pow_one] using (hl p).trans hs :
        (A.filter (fun j => u j = p)).card*d^1 ≤ 160*A.card)
  · intro p
    simpa only [tests,pow_one] using! degree_bound (k:=1) hd
      (by simpa only [pow_one] using (hr p).trans hs :
        (A.filter (fun j => v j = p)).card*d^1 ≤ 160*A.card)
  · exact fun p r => degree_bound hd ((hp p r).trans hs)

def popular (J : Finset L) (f : L → P) (m d : ℕ) : Finset P :=
  (J.image f).filter (fun p => m < (J.filter (fun j => f j = p)).card*d)

lemma not_popular {f : L → P} (ha : A ⊆ J)
    (hn : ∀ j ∈ A, f j ∉ popular J f m d) (p : P) :
    (A.filter (fun j => f j = p)).card*d ≤ m := by
  rcases (A.filter (fun j => f j = p)).eq_empty_or_nonempty with h0|⟨j,hj⟩
  · simp [h0]
  obtain ⟨ha',he⟩ := mem_filter.mp hj
  subst p
  refine (Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ ha))).trans ?_
  exact le_of_not_gt fun h => hn j ha' (mem_filter.mpr ⟨mem_image_of_mem f (ha ha'),h⟩)

omit [DecidableEq P] in
private lemma three_parts (A : Finset L) (u v w : L → Prop) [DecidablePred u]
    [DecidablePred v] [DecidablePred w] (h : ∀ j ∈ A, u j ∨ v j ∨ w j) :
    A.card ≤ 3*(A.filter u).card ∨ A.card ≤ 3*(A.filter v).card ∨
      A.card ≤ 3*(A.filter w).card := by
  classical
  have hs : A ⊆ A.filter u ∪ A.filter v ∪ A.filter w := by
    intro j hj
    rcases h j hj with hu|hv|hw
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,hu⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,hv⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,hw⟩)
  have hle := (card_le_card hs).trans (card_union_le _ _)
  have huv := card_union_le (A.filter u) (A.filter v)
  omega

/-- The retained position is the partner for none and the indicated
output for some b. The two other positions are tested independently. -/
def keep (table : Table L) (i : L) (p : Option Bool) (j : L) : L :=
  match p with
  | none => j
  | some b => table i j b

def testLeft (table : Table L) (i : L) (p : Option Bool) (j : L) : L :=
  match p with
  | none => table i j true
  | some _ => j

def testRight (table : Table L) (i : L) (p : Option Bool) (j : L) : L :=
  match p with
  | none => table i j false
  | some b => table i j (!b)

def Least (table : Table L) (g : L → P) (q : P → ℕ) (i : L)
    (p : Option Bool) (j : L) : Prop :=
  q (g (keep table i p j)) ≤ q (g (testLeft table i p j)) ∧
    q (g (keep table i p j)) ≤ q (g (testRight table i p j))

def RareTest (table : Table L) (g : L → P) (q : P → ℕ) (d : ℕ) (i : L) (J : Finset L) : Prop :=
  ∃ (p : Option Bool) (A : Finset L), A ⊆ J ∧
    (∀ j ∈ A, Least table g q i p j) ∧
    Good d A (g ∘ testLeft table i p) (g ∘ testRight table i p)

def FrequentTest (I : Finset L) (table : Table L) (g : L → P) (d : ℕ)
    (i : L) (J : Finset L) : Prop :=
  ∃ (b : L → Bool) (A : Finset L), A ⊆ J ∧ I.card ≤ 30*A.card ∧
    ∀ p ∈ A.image (fun j => g (table i j (b j))),
      Good d (A.filter fun j => g (table i j (b j)) = p) g
        (fun j => g (table i j (!b j)))

variable [DecidableEq L]

lemma Trimmed.rare_test (h : Trimmed I R table g Δ (d^2) i J)
    (hd : 0 < d) (hm : 0 < I.card)
    (hgroup : ∀ a, (J.filter (fun j => g j = a)).card * d^3 ≤ I.card)
    (ha : A ⊆ J) (hs : I.card ≤ 30*A.card)
    (hn : ∀ b : Bool, ∀ j ∈ A, g (table i j b) ∉
      popular J (fun j => g (table i j b)) I.card d) (q : P → ℕ) :
    RareTest table g q d i J := by
  classical
  have he : ∃ p, A.card ≤ 3*(A.filter (Least table g q i p)).card := by
    have h₁ := three_parts A (Least table g q i none) (Least table g q i (some true))
      (Least table g q i (some false)) (by
        intro j _
        simp only [Least,keep,testLeft,testRight,Bool.not_true,Bool.not_false]
        omega)
    exact h₁.elim (fun hh => ⟨none,hh⟩) (fun hh => hh.elim
      (fun hh => ⟨some true,hh⟩) (fun hh => ⟨some false,hh⟩))
  obtain ⟨p,hc⟩ := he
  let T := A.filter (Least table g q i p)
  have ht : T ⊆ J := (filter_subset _ _).trans ha
  have hdeg (b : Bool) := not_popular ht
    (fun j hj => hn b j (mem_filter.mp hj).1)
  have hdeg' (a) : (T.filter (fun j => g j = a)).card*d^2 ≤ I.card :=
    (Nat.mul_le_mul (card_le_card (filter_subset_filter _ ht))
      (Nat.pow_le_pow_right hd (by decide : 2 ≤ 3))).trans (hgroup a)
  refine ⟨p,T,ht,fun _ hj => (mem_filter.mp hj).2,?_⟩
  cases p with
  | none =>
    refine good_of_counts hd hm (by unfold T; omega) (hdeg true) (hdeg false) ?_
    intro a b
    refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (h.pairs {a,b})
    intro j hj
    obtain ⟨hj,ha,hb⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨ht hj,by simp only [outputPair,← ha,← hb,Function.comp_apply,
      testLeft,testRight]⟩
  | some b =>
    refine good_of_counts hd hm (by unfold T; omega) ?_ (hdeg (!b)) ?_
    · intro a
      exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) d)).trans (hdeg' a)
    · intro a r
      refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (hdeg' a)
      intro j hj
      obtain ⟨hj,ha,_⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj,ha⟩

omit [DecidableEq L] in
/-- Keep every designated output group supporting at least m/(160d) rows. -/
lemma retain_targets (A : Finset L) (f : L → P) (hd : 0 < d)
    (hs : m ≤ 20*A.card) (hn : (A.image f).card ≤ 2*d) :
    ∃ T ⊆ A, m ≤ 30*T.card ∧
      ∀ p ∈ T.image f, m ≤ 160*(T.filter (fun j => f j = p)).card*d := by
  let U := (A.image f).filter (fun p => 160*(A.filter (fun j => f j = p)).card*d < m)
  let V := A.filter (fun j => f j ∈ U)
  let T := A.filter (fun j => f j ∉ U)
  have h₁ : 160*V.card ≤ 2*m := by
    apply le_of_mul_le_mul_right _ hd
    have hu : U.card ≤ 2*d := (card_le_card (filter_subset _ _)).trans hn
    calc
      _ = ∑ p ∈ U, 160*(A.filter (fun j => f j = p)).card*d := by
        rw [← sum_mul,← mul_sum,sum_card_fiberwise_eq_card_filter]
      _ ≤ ∑ _p ∈ U, m := sum_le_sum fun _ hp => (mem_filter.mp hp).2.le
      _ = U.card * m := by simp
      _ ≤ 2*d*m := Nat.mul_le_mul_right _ hu
      _ = _ := by ring
  have h₂ : V.card + T.card = A.card := card_filter_add_card_filter_not _
  refine ⟨T,filter_subset _ _,by omega,?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  have he : T.filter (fun a => f a = f j) = A.filter (fun a => f a = f j) := by
    ext a
    simp only [T,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2]; exact hn⟩,h.2⟩⟩
  rw [he]
  exact le_of_not_gt fun hh => hn (mem_filter.mpr ⟨mem_image_of_mem f hj,hh⟩)

omit [DecidableEq L] in
private lemma parallel_of_partner {u v : L → P} (h : A ⊆ J)
    (hp : ∀ p, (J.filter (fun j => u j = p)).card*d^3 ≤ m) (p r : P) :
    (A.filter (fun j => u j = p ∧ v j = r)).card*d^3 ≤ m := by
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (hp p)
  intro j hj
  obtain ⟨hj,he,_⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h hj,he⟩

lemma Trimmed.frequent_test (h : Trimmed I R table g Δ (d^2) i J)
    (hd : 0 < d) (hm : 0 < I.card)
    (hgroup : ∀ a, (J.filter (fun j => g j = a)).card * d^3 ≤ I.card)
    (ha : A ⊆ J) (hs : I.card ≤ 20*A.card)
    (b : L → Bool) (hn : (A.image (fun j => g (table i j (b j)))).card ≤ 2*d) :
    FrequentTest I table g d i J := by
  let f := fun j => g (table i j (b j))
  let v := fun j => g (table i j (!b j))
  obtain ⟨T,ht,h₁,h₂⟩ := retain_targets A f hd hs hn
  refine ⟨b,T,ht.trans ha,h₁,?_⟩
  intro p hp
  let V := T.filter (fun j => f j = p)
  have hv : V ⊆ J := (filter_subset _ _).trans (ht.trans ha)
  have he : I.card ≤ 160*V.card*d := h₂ p hp
  have h₃ : 0 < 160*V.card := Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at he; omega)
  refine good_of_counts (m := 160*V.card) hd h₃ le_rfl ?_ ?_ ?_
  · intro a
    apply le_of_mul_le_mul_right _ hd
    rw [mul_assoc,← sq]
    exact (Nat.mul_le_mul (card_le_card (filter_subset_filter _ hv))
      (Nat.pow_le_pow_right hd (by decide : 2 ≤ 3))).trans ((hgroup a).trans he)
  · intro r
    apply le_of_mul_le_mul_right _ hd
    rw [mul_assoc,← sq]
    refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans ((h.pairs {p,r}).trans he)
    intro j hj
    obtain ⟨hj,hr⟩ := mem_filter.mp hj
    have hfj := (mem_filter.mp hj).2
    change f j = p at hfj
    refine mem_filter.mpr ⟨hv hj,?_⟩
    rw [← hfj,← hr]
    unfold outputPair f
    cases b j <;> simp [pair_comm]
  · intro a r
    apply le_of_mul_le_mul_right _ hd
    rw [mul_assoc,← pow_succ]
    exact (parallel_of_partner (v:=v) hv hgroup a r).trans he

theorem Trimmed.alternatives (h : Trimmed I R table g Δ (d^2) i J)
    (hd : 0 < d) (hm : 0 < I.card)
    (hgroup : ∀ a, (J.filter (fun j => g j = a)).card * d^3 ≤ I.card)
    (q : P → ℕ) : RareTest table g q d i J ∨ FrequentTest I table g d i J := by
  classical
  let f := fun b j => g (table i j b)
  let E := fun b => popular J (f b) I.card d
  let U := E true ∪ E false
  have hE : ∀ b, (E b).card ≤ d := fun b =>
    heavy_count (f b) J _ _ hm (card_le_card (h.subset.trans sdiff_subset))
  have hu : U.card ≤ 2*d :=
    (card_union_le _ _).trans (by have := hE true; have := hE false; omega)
  let rare := fun j => f true j ∉ U ∧ f false j ∉ U
  let A := J.filter rare
  let C := J.filter (fun j => ¬rare j)
  have he : A.card + C.card = J.card := card_filter_add_card_filter_not _
  by_cases ha : I.card ≤ 30*A.card
  · refine Or.inl (h.rare_test hd hm hgroup (filter_subset _ _) ha ?_ q)
    intro b j hj
    have hh := (mem_filter.mp hj).2
    cases b
    · exact fun hp => hh.2 (mem_union_right _ hp)
    · exact fun hp => hh.1 (mem_union_left _ hp)
  have hc : I.card ≤ 20*C.card := by have := h.many; omega
  let b := fun j => decide (f true j ∈ U)
  refine Or.inr (h.frequent_test hd hm hgroup (filter_subset _ _) hc b ?_)
  apply le_trans _ hu
  apply card_le_card
  apply image_subset_iff.mpr
  intro j hj
  have hn := (mem_filter.mp hj).2
  by_cases he : f true j ∈ U
  · simp [b,he,f]
  · have hf : f false j ∈ U := by by_contra! hf; exact hn ⟨he,hf⟩
    simpa [b,he] using hf

end Green27.Grouping
