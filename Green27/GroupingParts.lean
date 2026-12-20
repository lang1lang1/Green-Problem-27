import Green27.GroupingBoth
import Green27.GroupingCases

/-! The intermediate remainder. Each level supplies a finite set of
representatives shared by the three grouping constructions. -/

open Finset Real
open scoped Pointwise
noncomputable section

namespace Green27.Grouping
open Green27.Walk

variable {L P : Type*} [DecidableEq L] [DecidableEq P] [Fintype L] [Fintype P]
  {I R T : Finset L} {g : L → P} {q : P → ℕ} {B : P → Finset L}
  {table : Table L} {z K t lo hi : ℕ} {D : ℝ}
  {G : Type*} [AddCommGroup G] [DecidableEq G] {x : L → G} {y : P → L}
  {F : ℕ → Finset G} {s : Finset ℕ} {E H M A : Finset G}

def offsets (E M : Finset G) (s : Finset ℕ) (F B : ℕ → Finset G) (k : ℕ) :=
  higher s F k ∪ 4 • allowance E M (higher s F k) ∪ 4 • B k

structure Parts (A E : Finset G) (I : Finset L) (x : L → G) (table : Table L)
    (s : Finset ℕ) (F : ℕ → Finset G) (lo t r : ℕ) (D C : ℝ) where
  names : ℕ → Finset G
  marks : Finset G
  X : Finset G
  Y : Finset G
  B : ℕ → Finset G
  zero : ∀ k, 0 ∈ B k
  symmetric : ∀ k, -B k = B k
  marked : marks ⊆ A
  marks_bound : (marks.card:ℝ) ≤ C
  labels : ∀ k ∈ s, names k ⊆ A
  count : ∀ k ∈ s, ((names k).card:ℝ) ≤ 8081*D*((2:ℝ)^k)^3
  forms : ∀ i ∈ I, x i ∈ X ∪ Y ∨
    ∃ k ∈ s, ∃ a ∈ names k, x i - a ∈ offsets E marks s F B k
  pool : Finset L
  pool_ne : pool.Nonempty
  pool_le : pool.card ≤ 3*r
  mixed : ∀ j ∈ s, ∀ w ∈ B j, w ≠ 0 →
    ∃ (i y : L) (q : ℕ) (U V : Finset L) (f : L → L) (e : L → pool),
      (w = x i - x y ∨ -w = x i - x y) ∧
      Oriented I table i V f (fun l => (e l).val) ∧ (∀ l ∈ V, f l ∈ U) ∧
      (∀ l ∈ U, x l - x y ∈ higher s F j) ∧ 2^j ≤ q ∧
      U.card*q^3 ≤ 2*t ∧ Fintype.card L*q^3 ≤ 3*(t*r) ∧ r*2^j ≤ V.card*q^3
  direct : ∀ N c : ℕ, N ≤ c*(2^lo)^c*t →
    DirectBound A X (E + higher s F lo) t lo N c ∧
    DirectBound A Y (E + higher s F lo) t lo N c

omit [Fintype L] [DecidableEq L] [DecidableEq P] in
lemma Family.small (fam : Family x (Ico lo hi) F I.card D q B y)
    (hd : 0 < D) (hb : ∀ j ∈ Ico lo hi, D*((2:ℝ)^j)^3 ≤ I.card)
    (ht : (I.card:ℝ) ≤ t*D) (hl : 0 < lo) (hk : t ≤ K) (a : P) :
    (B a).card ≤ K := by
  have hq : 2 ≤ 2^(q a) := by
    have h : 1 ≤ q a := hl.trans_le (mem_Ico.mp (fam.level a)).1
    exact (by simpa using Nat.pow_le_pow_right (n:=2) (by decide) h)
  have he : 2 ≤ (2^(q a))^3 :=
    hq.trans (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _)
  have h := (Nat.mul_le_mul_left _ he).trans (fam.nat_size hd hb ht a)
  omega

omit [Fintype L] [DecidableEq P] [Fintype P] in
private lemma block_names {u : ℕ} {U : Finset (Finset L)}
    (hx : ∀ i, x i ∈ A) (h : Blocks x H T u U) :
    ∃ Q ⊆ A, Q.card ≤ U.card ∧ ∀ i ∈ T, ∃ a ∈ Q, x i - a ∈ 4 • H := by
  obtain ⟨Q,hQ,hc,he⟩ := h.representatives
  refine ⟨Q.image x,image_subset_iff.mpr (fun i _ => hx i),card_image_le.trans hc,?_⟩
  intro i hi
  obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp (he (mem_image_of_mem x hi))
  exact ⟨a,ha,by rwa [← he,add_sub_cancel_left]⟩

omit [Fintype L] [DecidableEq L] [DecidableEq P] in
private lemma level_card (fam : Family x s F I.card D q B y) (k : ℕ)
    {Q U V : Finset G} (hd : 1 ≤ D) (hl : lo ≤ k)
    (hq : (Q.card:ℝ) ≤ 100*D*((2:ℝ)^k)^3)
    (hu : (U.card:ℝ) ≤ 7841*D*((2:ℝ)^k)^3)
    (hv : (V.card:ℝ) ≤ 90*(2:ℝ)^lo*D+1) :
    ((((univ.filter (fun a => q a = k)).image (x ∘ y) ∪ Q ∪ U ∪ V).card):ℝ)
      ≤ 8081*D*((2:ℝ)^k)^3 := by
  let Y := (univ.filter (fun a => q a = k)).image (x ∘ y)
  have hy : (Y.card:ℝ) ≤ 49*D*((2:ℝ)^k)^3 :=
    (Nat.cast_le.mpr card_image_le).trans (fam.level_count k)
  have hp := one_le_pow₀ (n:=k) (by norm_num : (1:ℝ) ≤ 2)
  have hn := one_le_pow₀ (n:=3) hp
  have hle : (2:ℝ)^lo*D ≤ ((2:ℝ)^k)^3*D :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl).trans
      (le_self_pow₀ hp (by decide : (3:ℕ) ≠ 0))) (by linarith)
  have hs : ((Y ∪ Q ∪ U ∪ V).card:ℝ) ≤ Y.card + (Q.card:ℝ) + U.card + V.card := by
    exact_mod_cast (show (Y ∪ Q ∪ U ∪ V).card ≤ Y.card + Q.card + U.card + V.card by
      have := card_union_le Y Q
      have := card_union_le (Y ∪ Q) U
      have := card_union_le (Y ∪ Q ∪ U) V
      omega)
  linarith only [hs,hy,hq,hu,hv,hle,one_le_mul_of_one_le_of_one_le hd hn]

variable [Nonempty P]

theorem intermediate (hr : Residue I R table K t lo) (hR : 0 < R.card)
    (hM : Fintype.card L ≤ 3*I.card) (hR' : Fintype.card L ≤ I.card + 2*R.card)
    (hl : 2 ≤ lo) (ht : 2^lo ≤ t) (hd : D*t = (K:ℝ)^2) (hD : 1 ≤ D)
    (hmid : R.card*(2^lo)^2*K^2 ≤ I.card*t^2) (hm : I.card ≤ K^2)
    (hs : AtScale A K t) (hA : 0 ∈ A) (hx : ∀ i, x i ∈ A)
    (h : TableBounds I x table E) (he : 0 ∈ E) (hsym : -E = E)
    (fam : Family x (Ico lo hi) F I.card D q B y) (hf : ∀ j, 0 ∈ F j)
    (hneg : ∀ j, -F j = F j) (hg : ∀ a ∈ I \ R, a ∈ B (g a))
    (hb : ∀ j ∈ Ico lo hi, D*((2:ℝ)^j)^3 ≤ I.card)
    (hpop : ∀ j ∈ Ico lo hi, Fintype.card L*(2^j)^3 ≤ 3*(t*R.card))
    (hz : 0 < z) (hk : K*z^3 ≤ I.card)
    (hn : ¬∃ i J S, Pool I R table B (z^2) i J S)
    {C : ℝ} (hc : ∀ a ≤ I.card, markBudget a (Fintype.card P) z ≤ C) :
    Nonempty (Parts A E I x table (Ico lo hi) F lo t R.card D C) := by
  classical
  let W : ℕ := 2^lo
  let pool := univ \ (I \ R)
  have hpool : pool.Nonempty := by
    obtain ⟨i,hi⟩ := card_pos.mp hR
    exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_sdiff.mp hh).2 hi⟩⟩
  have : Nonempty ↥(univ \ (I \ R)) := hpool.to_subtype
  have : Nonempty L := ⟨hpool.choose⟩
  have hw : 2 ≤ W := (show 2 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) hl)
  have h₀ : 0 < lo := by omega
  have h₁ : 0 < t := hs.1
  have h₂ : 0 < D := zero_lt_one.trans_le hD
  have h₃ : R.card ≤ I.card := card_le_card hr.subset
  have h₄ : 0 < I.card := hR.trans_le h₃
  have h₅ : (I.card:ℝ) ≤ t*D := by rw [mul_comm,hd]; exact_mod_cast hm
  have hrare := middle_fraction h₁ hs.2.1 hw hmid
  obtain ⟨T₀,T₁,T₂,hT,_,_,_,hboth,⟨a⟩,hneither⟩ :=
    hr.trichotomy h₁ hd hl hrare (B := B) (fun u hu => ⟨g u,hg u hu⟩)
  have hT₀ : T₀ ⊆ R := by rw [hT]; exact subset_union_left.trans subset_union_left
  obtain ⟨S,c,U,V,hS,hu,hv⟩ := grouped_outputs hz h₄ hD hM hg
    (fam.small h₂ hb h₅ h₀ hs.2.1) hk (fun i hi => ⟨hT₀ hi,hboth i hi⟩)
    hn h hsym fam hf hneg
  obtain ⟨c',U',hu',hlow⟩ := a.select fam hD hR h₃ h₀
  let s := Ico lo hi
  let M := S.image (x ∘ y)
  let H := fun k => allowance E M (higher s F k)
  let B' := a.differences q R.card x y
  have hQ : ∀ k ∈ s, ∃ Q ⊆ A, (Q.card:ℝ) ≤ 100*D*((2:ℝ)^k)^3 ∧
      ∀ i ∈ colorClass T₀ c k, ∃ b ∈ Q, x i - b ∈ 4 • H k := by
    intro k hks
    obtain ⟨Q,hQ,hc,he⟩ := block_names hx (hu k hks).1
    exact ⟨Q,hQ,(Nat.cast_le.mpr hc).trans (hu k hks).2,he⟩
  have hQ' : ∀ k ∈ s, ∃ Q ⊆ A, (Q.card:ℝ) ≤ 7841*D*((2:ℝ)^k)^3 ∧
      ∀ i ∈ colorClass T₁ c' k, ∃ b ∈ Q, x i - b ∈ 4 • B' k := by
    intro k hks
    obtain ⟨Q,hQ,hc,he⟩ := block_names hx (hu' k hks).1
    exact ⟨Q,hQ,(Nat.cast_le.mpr hc).trans (hu' k hks).2,he⟩
  choose! Q hq hlq hq' using hQ
  choose! U₁ hU hlU hU' using hQ'
  obtain ⟨V₁,hV,hVcard,hV'⟩ := block_names hx hv.1
  let names := fun k => (univ.filter fun b => q b = k).image (x ∘ y) ∪ Q k ∪ U₁ k ∪ V₁
  let X := (T₁.filter fun i => c' i ∉ s).image x
  let Y := T₂.image x
  have he' : 0 ∈ E + higher s F lo := by simpa using add_mem_add he (zero_higher s F lo hf)
  have hs' : ∀ f ∈ E + higher s F lo, -f ∈ E + higher s F lo := by
    have e : -(E + higher s F lo) = E + higher s F lo := by
      rw [neg_add,hsym,symm_higher _ _ _ hneg]
    exact fun f h => e ▸ neg_mem_neg h
  have hp := hr.enlarged hR'
  refine ⟨names,M,X,Y,B',fun _ => mem_insert_self _ _,fun _ => signed_neg _,
    image_subset_iff.mpr (fun _ _ => hx _),
    (Nat.cast_le.mpr card_image_le).trans (hS.trans (hc _ ((card_le_card hT₀).trans h₃))),
    ?_,?_,?_,pool,hpool,hp,a.witness fam h₂ hb h₅ hR h₀ hpop hf,?_⟩
  · intro k hk
    exact union_subset (union_subset (union_subset (image_subset_iff.mpr (fun _ _ => hx _))
      (hq k hk)) (hU k hk)) hV
  · intro k hk
    exact level_card fam k hD (mem_Ico.mp hk).1 (hlq k hk) (hlU k hk)
      ((Nat.cast_le.mpr hVcard).trans hv.2)
  · intro i hi'
    by_cases hiR : i ∈ R
    · have ht' : i ∈ T₀ ∪ T₁ ∪ T₂ := hT ▸ hiR
      rcases mem_union.mp ht' with hh|hh
      · rcases mem_union.mp hh with hi|hi
        · by_cases hh : c i ∈ s
          · obtain ⟨b,hb,he⟩ := hq' _ hh i (mem_filter.mpr ⟨hi,rfl⟩)
            exact Or.inr ⟨c i,hh,b,mem_union_left _ (mem_union_left _ (mem_union_right _ hb)),
              mem_union_left _ (mem_union_right _ he)⟩
          · obtain ⟨b,hb,he⟩ := hV' i (mem_filter.mpr ⟨hi,hh⟩)
            have hlo : lo ∈ s := by
              obtain ⟨_,hu⟩ := mem_Ico.mp (fam.level (g i))
              exact mem_Ico.mpr ⟨le_rfl,(mem_Ico.mp (fam.level (g i))).1.trans_lt hu⟩
            exact Or.inr ⟨lo,hlo,b,mem_union_right _ hb,mem_union_left _ (mem_union_right _ he)⟩
        · by_cases hh : c' i ∈ s
          · obtain ⟨b,hb,he⟩ := hU' _ hh i (mem_filter.mpr ⟨hi,rfl⟩)
            exact Or.inr ⟨c' i,hh,b,mem_union_left _ (mem_union_right _ hb),mem_union_right _ he⟩
          · exact Or.inl (mem_union_left _ (mem_image_of_mem x (mem_filter.mpr ⟨hi,hh⟩)))
      · exact Or.inl (mem_union_right _ (mem_image_of_mem x hh))
    · have hgi := hg i (mem_sdiff.mpr ⟨hi',hiR⟩)
      refine Or.inr ⟨q (g i),fam.level _,x (y (g i)),?_,mem_union_left _
        (mem_union_left _ (fam.higher_offsets hf le_rfl hgi))⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image_of_mem (x ∘ y) (mem_filter.mpr ⟨mem_univ _,rfl⟩))))
  · intro N c hN
    obtain ⟨hr',hc'⟩ := middle_sizes (h₁.trans_le hs.2.1) h₁ hw hm hmid
    rw [← (eq_div_iff (by exact_mod_cast h₁.ne' : (t:ℝ) ≠ 0)).mpr hd] at hc'
    have hscale : ∀ u : ℕ, 1 ≤ u → u ≤ t → log (u • A).card ≤
        log (t • A).card * √((u:ℝ)/t) := fun u hu ht => hs.2.2 u hu (ht.trans hs.2.1)
    exact ⟨a.direct fam h h₂ hb hr' hp hc' h₄ hM h₀ ht hN hA hx hf he' hs' hscale c' hlow,
      ungrouped_direct h h₂ hr' hp hc' h₄ h₃ hM h₀ ht hN hA hx (zero_higher s F lo hf)
        he' hs' hscale (fun i hi => neither_data (hneither i hi) (by positivity))⟩

end Green27.Grouping
