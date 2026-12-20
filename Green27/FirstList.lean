import Green27.Thinning

/-! Iterating the table preparation with an explicit budget for the
number of rounds and the first list of marks. -/

open Finset
open scoped Pointwise
namespace Green27.Preparation
open Walk
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def errors (P : Finset G) (r : ℕ) := 10^r • (P-P)

lemma errors_symm (P : Finset G) (r : ℕ) : -errors P r = errors P r := by
  unfold errors
  rw [← neg_nsmul,sub_eq_add_neg,neg_add,neg_neg,add_comm (-P)]

lemma errors_zero {P : Finset G} (h : 0 ∈ P) (r : ℕ) : 0 ∈ errors P r :=
  zero_mem_nsmul (by simpa using sub_mem_sub h h)

/-- Representatives and their blocks after r rounds. All representatives
are actual labels. Each transition preserves every surviving representative. -/
structure Blocks (A : Finset G) (D U : ℕ) where
  S : Finset G
  f : G → S
  sub : S ⊆ A
  hit : ∀ i : S, ∃ a ∈ A, f a = i
  r : ℕ
  P : Finset G
  zero : 0 ∈ P
  marked : P ⊆ A
  rounds : r*U + 2*S.card ≤ 2*A.card
  budget : D*P.card + 4*S.card ≤ D + 4*A.card
  offset : ∀ a ∈ A, a - (f a).val ∈ errors P r

namespace Blocks
variable {A : Finset G} {D U : ℕ}

def start (D U : ℕ) (h : 0 ∈ A) : Blocks A D U where
  S := A
  f a := if ha : a ∈ A then ⟨a,ha⟩ else ⟨0,h⟩
  sub := Subset.refl _
  hit i := ⟨i.val,i.property,by simp [i.property]⟩
  r := 0
  P := {0}
  zero := mem_singleton_self _
  marked := singleton_subset_iff.mpr h
  rounds := by simp
  budget := by simp
  offset a ha := by simp [ha,errors]

variable (p : Blocks A D U)

def block (j : p.S) := A.filter (fun a => p.f a = j)

def active (k : ℕ) := univ.filter (fun j : p.S => (p.block j).card < k)

lemma root_count (k : ℕ) : (p.S.card - (p.active k).card)*k ≤ A.card := by
  let J := (univ : Finset p.S) \ p.active k
  have hJ : J.card = p.S.card - (p.active k).card := by
    unfold J
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe]
  rw [← hJ]
  calc
    _ = ∑ _ ∈ J, k := by simp
    _ ≤ ∑ j ∈ J, (p.block j).card := sum_le_sum (by
      intro j hj
      exact le_of_not_gt (fun he => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,he⟩)))
    _ ≤ _ := by
      unfold block
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

lemma absorb {P Q : Finset G} (hq : P ⊆ Q) (hz : 0 ∈ P) (r : ℕ) {u v a b : G}
    (hu : u ∈ errors P r) (hv : v - (a-b) ∈ 8 • errors P r) (ha : a ∈ Q) (hb : b ∈ Q) :
    u+v ∈ errors Q (r+1) := by
  have h : u+(v-(a-b)) ∈ (9*10^r) • (P-P) := by
    rw [Nat.mul_comm, mul_nsmul]
    change _ ∈ 9 • errors P r
    rw [show (9:ℕ) = 1+8 by decide, add_nsmul,one_nsmul]
    exact add_mem_add hu hv
  have h0 : 0 ∈ Q-Q := by simpa using sub_mem_sub (hq hz) (hq hz)
  have hq' : P-P ⊆ Q-Q := sub_subset_sub hq hq
  have hh := add_mem_add (nsmul_subset_nsmul_left hq' h) (sub_mem_sub ha hb)
  have he : u+v ∈ (9*10^r+1) • (Q-Q) := by
    rw [succ_nsmul]
    convert hh using 1
    abel
  apply nsmul_subset_nsmul (Subset.refl _) h0 _ he
  rw [pow_succ]
  have : 0 < 10^r := by positivity
  omega

theorem merge (B M : Finset p.S) (hu : U ≤ 2*B.card) (hm : D*M.card ≤ 4*B.card)
    (h : ∀ i ∈ B, ∃ j ∉ B, edge Subtype.val (8 • errors p.P p.r) M i j) :
    ∃ q : Blocks A D U, q.S.card + B.card = p.S.card := by
  have hg : ∀ i : p.S, ∃ j ∉ B, (i ∉ B → j = i) ∧
      edge Subtype.val (8 • errors p.P p.r) M i j := by
    intro i
    by_cases hi : i ∈ B
    · obtain ⟨j,hj,he⟩ := h i hi
      exact ⟨j,hj,fun hn => (hn hi).elim,he⟩
    · refine ⟨i,hi,fun _ => rfl,0,mem_insert_self _ _,0,mem_insert_self _ _,?_⟩
      simpa using (zero_mem_nsmul (n:=8) (errors_zero p.zero p.r))
  choose g hg hfix he using hg
  let S' := (univ \ B).image Subtype.val
  let f' : G → S' := fun a => ⟨(g (p.f a)).val,
    mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,hg _⟩)⟩
  let P' := p.P ∪ M.image Subtype.val
  have hcard : S'.card + B.card = p.S.card := by
    unfold S'
    rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset (subset_univ _),
      Nat.sub_add_cancel (card_le_card (subset_univ _)),card_univ,Fintype.card_coe]
  have hs (W : Finset p.S) : W.image Subtype.val ⊆ A := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact p.sub i.property
  have hp' : p.P ⊆ P' := subset_union_left
  refine ⟨⟨S',f',hs _,?_,p.r+1,P',hp' p.zero,union_subset p.marked (hs _),?_,?_,?_⟩,hcard⟩
  · rintro ⟨z,hz⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,he⟩ := p.hit i
    refine ⟨a,ha,Subtype.ext ?_⟩
    change (g (p.f a)).val = i.val
    rw [he,hfix i (mem_sdiff.mp hi).2]
  · rw [Nat.add_mul,one_mul]
    have := p.rounds
    omega
  · have hpc : P'.card ≤ p.P.card + M.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have hcost := Nat.mul_le_mul_left D hpc
    rw [Nat.mul_add] at hcost
    have := p.budget
    omega
  · intro a ha
    obtain ⟨b,hb,c,hc,he'⟩ := he (p.f a)
    have hh : insert 0 (M.image Subtype.val) ⊆ P' := insert_subset (hp' p.zero) subset_union_right
    change a - (g (p.f a)).val ∈ errors P' (p.r+1)
    rw [← sub_add_sub_cancel a (p.f a).val (g (p.f a)).val]
    exact absorb hp' p.zero p.r (p.offset a ha) he' (hh hb) (hh hc)

end Blocks

variable {A : Finset G} {D U k : ℕ}

/-- Output of the first-list construction. The same blocks supply the
representatives, the original labels and the offsets in every table row. -/
structure Prepared (A : Finset G) (D U k : ℕ) where
  p : Blocks A D U
  I : Finset p.S
  T : Table p.S
  active : I ⊆ p.active k
  exceptional : (p.active k).card < I.card + U
  table : TableBounds I Subtype.val T (8 • errors p.P p.r)
  multiplicity : ∀ z, (preimages I T z).card ≤ 4
  degree : ∀ i ∈ I, ∀ u, (partners I T i u).card < D

theorem Prepared.sizes (d : Prepared A D U k) (h : A.card ≤ k^2)
    (hk : 0 < k) (hu : k ≤ U) :
    (d.I.card ≤ U ∧ d.p.S.card ≤ 3*U) ∨
      (U < d.I.card ∧ d.p.S.card ≤ 3*d.I.card) := by
  have hroot := d.p.root_count k
  rw [sq] at h
  have hc := Nat.le_of_mul_le_mul_right (hroot.trans h) hk
  have := d.exceptional
  omega

variable [Finite G]

private theorem prepare_from (ha : NoUniqueSums A) (hD : 0 < D) (hU : 0 < U)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac) (p : Blocks A D U) :
    Nonempty (Prepared A D U k) := by
  have hs := errors_symm p.P p.r
  obtain ⟨T,ht,hcard,hd⟩ := make_table (p.active k) Subtype.val p.block A
    (errors p.P p.r) ha hs (errors_zero p.zero p.r) (by
      intro i hi
      obtain ⟨a,ha,e⟩ := p.hit i
      exact ⟨⟨a,mem_filter.mpr ⟨ha,e⟩⟩,(mem_filter.mp hi).2⟩)
    (fun _ => filter_subset _ _) (fun a ha => ⟨p.f a,mem_filter.mpr ⟨ha,rfl⟩⟩) (by
      intro i a hi
      obtain ⟨ha,rfl⟩ := mem_filter.mp hi
      exact p.offset a ha) hp
  rcases prepare_round ht (by rw [← neg_nsmul,hs]) hd D U hD with
    ⟨I,hi,hc,hdeg⟩|⟨B,_,M,hu,hm,h⟩
  · have hpre (z : Sym2 p.S) : (preimages I T z).card ≤ 4 := by
      apply le_trans _ (hcard z)
      apply card_le_card
      intro t ht
      obtain ⟨ht,hz⟩ := mem_filter.mp ht
      obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp ht
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hi h₁,hi h₂,hne⟩,hz⟩
    refine ⟨⟨p,I,T,hi,hc,⟨?_,fun _ he => local_of_global hpre he⟩,hpre,hdeg⟩⟩
    intro i hii j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact ht.equation i (hi hii) j (mem_erase.mpr ⟨hne,hi hj'⟩)
  · obtain ⟨q,hq⟩ := p.merge B M hu hm h
    have hlt : q.S.card < p.S.card := by omega
    exact prepare_from ha hD hU hp q
termination_by p.S.card

/-- Section 2.5. The number of marks P (including zero) and rounds r
satisfy D |P| ≤ D + 4 |A| and r U ≤ 2 |A|. Each individual offset is a
sum of at most 10^r differences of marks. -/
theorem prepare (h0 : 0 ∈ A) (ha : NoUniqueSums A) (hD : 0 < D) (hU : 0 < U)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac) :
    Nonempty (Prepared A D U k) :=
  prepare_from ha hD hU hp (Blocks.start D U h0)

end Green27.Preparation
