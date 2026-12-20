import Green27.SeedTheorem

/-!
# Ordered representations

The tuples in a fiber are functions on Fin b. Repetitions are allowed
and a permutation counts separately when it changes the tuple.
-/

namespace Green27
open Finset
open scoped Pointwise
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {b : ℕ}

/-- Ordered representations of s by exactly b summands in A. -/
def fiber (b : ℕ) (A : Finset G) (s : G) :=
  univ.filter fun f : Fin b → A => ∑ i, (f i).val = s

/-- Minimum taken over the sums which have a representation. -/
def nu (b : ℕ) (A : Finset G) (ha : A.Nonempty) :=
  (b • A).inf' ha.nsmul fun s => (fiber b A s).card

lemma le_nu_iff (ha : A.Nonempty) (b n : ℕ) :
    n ≤ nu b A ha ↔ ∀ f : Fin b → A, n ≤ (fiber b A (∑ i, (f i).val)).card := by
  rw [nu,le_inf'_iff]
  constructor
  · exact fun h f => h _ (mem_nsmul.mpr ⟨f,List.sum_ofFn⟩)
  · intro h s hs
    obtain ⟨f,rfl⟩ := mem_nsmul.mp hs
    rw [List.sum_ofFn]
    exact h f

lemma two_le_nu_iff (ha : A.Nonempty) (b : ℕ) :
    2 ≤ nu b A ha ↔ ∀ f : Fin b → A, ∃ g : Fin b → A,
      (∑ i, (g i).val) = ∑ i, (f i).val ∧ g ≠ f := by
  rw [le_nu_iff]
  constructor
  · intro h f
    obtain ⟨g,hg,u,hu,hne⟩ := one_lt_card.mp (h f)
    by_cases he : g = f
    · exact ⟨u,(mem_filter.mp hu).2,he ▸ hne.symm⟩
    exact ⟨g,(mem_filter.mp hg).2,he⟩
  · intro h f
    obtain ⟨g,hg,hne⟩ := h f
    exact one_lt_card.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hg⟩,f,
      mem_filter.mpr ⟨mem_univ _,rfl⟩,hne⟩

omit [DecidableEq G] in
lemma replacement_iff {x : G} (hx : x ∈ A) :
    (∃ u, Replacement b A x u) ↔ ∃ f : Fin b → A,
      (∑ i, (f i).val) = b • x ∧ f ≠ fun _ => ⟨x,hx⟩ := by
  constructor
  · rintro ⟨u,hu,hs,hmem,y,hy,hne⟩
    have hl := (Multiset.length_toList u).trans hu
    let g := fun i : Fin b => u.toList.get (Fin.cast hl.symm i)
    have he : List.ofFn g = u.toList := (List.ofFn_congr hl _).symm.trans (List.ofFn_get _)
    have hg (i : Fin b) : g i ∈ u :=
      Multiset.mem_toList.mp (he ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)
    let f := fun i : Fin b => (⟨g i,hmem _ (hg i)⟩ : A)
    refine ⟨f,?_,?_⟩
    · change ∑ i, g i = b • x
      rw [← List.sum_ofFn,he,← Multiset.sum_coe,Multiset.coe_toList,hs]
    intro h
    have hy' := Multiset.mem_toList.mpr hy
    rw [← he] at hy'
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy'
    exact hne (congrArg Subtype.val (congrFun h i))
  · rintro ⟨f,hf,hne⟩
    refine ⟨↑(List.ofFn fun i => (f i).val),by simp,?_,?_,?_⟩
    · rw [Multiset.sum_coe,List.sum_ofFn,hf]
    · intro y hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hy)
      exact (f i).property
    · by_contra! h
      apply hne
      funext i
      exact Subtype.ext (h _ (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)))

/-- It suffices to test constant tuples. An unequal pair of entries
in any other tuple can be interchanged. -/
theorem diagonal_iff_nu (ha : A.Nonempty) (hb : 1 ≤ b) :
    Diagonal b A ↔ 2 ≤ nu b A ha := by
  rw [two_le_nu_iff]
  constructor
  · intro h f
    by_cases hn : ∃ i j, f i ≠ f j
    · obtain ⟨i,j,hij⟩ := hn
      refine ⟨fun l => f (Equiv.swap i j l), Equiv.sum_comp (Equiv.swap i j) (fun l => (f l).val),?_⟩
      intro he
      have hij' := congrFun he i
      simp only [Equiv.swap_apply_left] at hij'
      exact hij hij'.symm
    push Not at hn
    let x := f ⟨0,hb⟩
    have he : f = fun _ => x := funext fun i => hn i _
    rw [he]
    simpa using (replacement_iff x.property).mp (h x x.property)
  · intro h x hx
    exact (replacement_iff hx).mpr (by simpa using h (fun _ => ⟨x,hx⟩))

theorem ternary_iff_nu (ha : A.Nonempty) : Ternary A ↔ 2 ≤ nu 3 A ha :=
  Iff.trans ⟨Ternary.diagonal,Diagonal.ternary⟩ (diagonal_iff_nu ha (by decide))

omit [DecidableEq G] in
lemma double_inj_of_odd (h : Odd (Nat.card G)) (x y : G) (he : x+x = y+y) : x = y := by
  have ht : 2 • (x-y) = 0 := by rw [smul_sub,two_nsmul,two_nsmul,he,sub_self]
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero ht) with ho|ho
  · have hz := addOrderOf_nsmul_eq_zero (x-y)
    rw [ho,one_nsmul] at hz
    exact sub_eq_zero.mp hz
  · exact (h.not_two_dvd_nat (ho ▸ addOrderOf_dvd_natCard (x-y))).elim

theorem balanced_iff_nu (ha : A.Nonempty) (ho : Odd (Nat.card G)) :
    (∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x+x=y+z ∧ y≠z) ↔ 2 ≤ nu 2 A ha := by
  rw [← diagonal_iff_nu ha (by decide)]
  constructor
  · intro h x hx
    obtain ⟨y,hy,z,hz,he,hne⟩ := h x hx
    refine ⟨y ::ₘ z ::ₘ 0,by simp,by simpa [two_nsmul] using he.symm,by simp [hy,hz],?_⟩
    by_cases e : y = x
    · exact ⟨z,by simp,e ▸ hne.symm⟩
    exact ⟨y,by simp,e⟩
  · intro h x hx
    obtain ⟨u,hu,he,hm,y,hy,hne⟩ := h x hx
    obtain ⟨z,w,rfl⟩ := Multiset.card_eq_two.mp hu
    have hs : x+x = z+w := by simpa [two_nsmul] using he.symm
    refine ⟨z,hm _ (by simp),w,hm _ (by simp),hs,?_⟩
    rintro rfl
    have hz := double_inj_of_odd ho x z hs
    simp [← hz] at hy
    exact hne hy

private def pair (x y : A) : Fin 2 → A := fun i => if i = 0 then x else y

omit [AddCommGroup G] [DecidableEq G] in
@[simp] private lemma pair_zero (x y : A) : pair x y 0 = x := rfl
omit [AddCommGroup G] [DecidableEq G] in
@[simp] private lemma pair_one (x y : A) : pair x y 1 = y := rfl

private lemma pair_mem {x y : A} {s : G} (he : x.val+y.val=s) : pair x y ∈ fiber 2 A s :=
  mem_filter.mpr ⟨mem_univ _,by simpa [Fin.sum_univ_two] using he⟩

omit [AddCommGroup G] [DecidableEq G] in
private lemma pair_eq {x y : A} {f : Fin 2 → A}
    (he : x.val=(f 0).val ∧ y.val=(f 1).val) : pair x y = f := by
  funext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact Subtype.ext he.1
  · exact Subtype.ext he.2

omit [AddCommGroup G] [DecidableEq G] in
private lemma pair_ne {x y z w : A}
    (hne : ¬ (x.val=z.val ∧ y.val=w.val)) : pair x y ≠ pair z w := by
  intro h
  exact hne ⟨congrArg Subtype.val (congrFun h 0),congrArg Subtype.val (congrFun h 1)⟩

/-- In an odd-order group, three ordered pairs are equivalent to
two different unordered pairs, including diagonal pairs. -/
theorem noUniqueSums_iff_nu (ha : A.Nonempty) (ho : Odd (Nat.card G)) :
    NoUniqueSums A ↔ 3 ≤ nu 2 A ha := by
  rw [le_nu_iff]
  constructor
  · intro h f
    let x := f 0
    let y := f 1
    obtain ⟨c,hc,d,hd,he,hne⟩ := h x x.property y y.property
    let z : A := ⟨c,hc⟩
    let w : A := ⟨d,hd⟩
    rw [Fin.sum_univ_two]
    change 3 ≤ (fiber 2 A (x.val+y.val)).card
    have hw : pair x y ≠ pair z w := pair_ne (fun eq => hne (.inl eq))
    by_cases hxy : x.val = y.val
    · have hz : z.val ≠ w.val := by
        intro heq
        change c = d at heq
        rw [← hxy,heq] at he
        have ht := double_inj_of_odd ho _ _ he
        exact hne (.inl ⟨ht.trans heq.symm,hxy.symm.trans ht⟩)
      exact two_lt_card.mpr ⟨pair x y,pair_mem rfl,pair z w,pair_mem he.symm,
        pair w z,pair_mem ((add_comm d c).trans he.symm),hw,
        pair_ne (fun e => hne (.inr e)),pair_ne (fun e => hz e.1)⟩
    exact two_lt_card.mpr ⟨pair x y,pair_mem rfl,pair z w,pair_mem he.symm,
      pair y x,pair_mem (add_comm _ _),hw,pair_ne (fun e => hxy e.1),
      pair_ne (fun e => hne (.inr ⟨e.2.symm,e.1.symm⟩))⟩
  · intro h x hx y hy
    let u : A := ⟨x,hx⟩
    let v : A := ⟨y,hy⟩
    have hcard := h (pair u v)
    rw [Fin.sum_univ_two,pair_zero,pair_one] at hcard
    by_contra! hn
    have hsub : fiber 2 A (x+y) ⊆ {pair u v,pair v u} := by
      intro f hf
      have he := (mem_filter.mp hf).2
      rw [Fin.sum_univ_two] at he
      rcases hn _ (f 0).property _ (f 1).property he.symm with e|e
      · exact mem_insert.mpr (.inl (pair_eq e).symm)
      exact mem_insert.mpr (.inr (mem_singleton.mpr (pair_eq ⟨e.2,e.1⟩).symm))
    exact (not_le.mpr hcard) ((card_le_card hsub).trans card_le_two)

omit [DecidableEq G] in
lemma NoUniqueSums.three_le_card (h : NoUniqueSums A) (ha : A.Nonempty)
    (ho : Odd (Nat.card G)) : 3 ≤ A.card := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨u,hu,v,hv,he,hne⟩ := h x hx x hx
  have h₁ : x ≠ u := by
    rintro rfl
    exact hne (.inl ⟨rfl,add_left_cancel he⟩)
  have h₂ : x ≠ v := by
    rintro rfl
    exact h₁ (add_right_cancel he)
  have h₃ : u ≠ v := by
    rintro rfl
    exact h₁ (double_inj_of_odd ho _ _ he)
  exact two_lt_card.mpr ⟨x,hx,u,hu,v,hv,h₁,h₂,h₃⟩

theorem minimum_eq_ordered (G : Type*) [AddCommGroup G] [DecidableEq G]
    (ho : Odd (Nat.card G)) :
    minimum G = sInf {n : ℕ | ∃ A : Finset G, ∃ ha : A.Nonempty, 3 ≤ nu 2 A ha ∧ A.card = n} := by
  unfold minimum
  congr 1
  ext n
  constructor
  · rintro ⟨A,rfl,hc,h⟩
    have ha := card_pos.mp (by omega : 0 < A.card)
    exact ⟨A,ha,(noUniqueSums_iff_nu ha ho).mp h,rfl⟩
  · rintro ⟨A,ha,h,rfl⟩
    have hn := (noUniqueSums_iff_nu ha ho).mpr h
    exact ⟨A,rfl,(by decide : 2 ≤ 3).trans (hn.three_le_card ha ho),hn⟩

theorem seedMin_eq_ordered (b p : ℕ) (hb : 1 ≤ b) :
    seedMin b p = sInf {n : ℕ | ∃ A : Finset (ZMod p), ∃ ha : A.Nonempty,
      2 ≤ nu b A ha ∧ A.card = n} := by
  unfold seedMin
  congr 1
  ext n
  constructor
  · rintro ⟨A,ha,h,rfl⟩
    exact ⟨A,ha,(diagonal_iff_nu ha hb).mp h,rfl⟩
  · rintro ⟨A,ha,h,rfl⟩
    exact ⟨A,ha,(diagonal_iff_nu ha hb).mpr h,rfl⟩

theorem sumsetMin_eq_ordered (b p : ℕ) (hb : 1 ≤ b) :
    sumsetMin b p = sInf {n : ℕ | ∃ A : Finset (ZMod p), ∃ ha : A.Nonempty,
      2 ≤ nu b A ha ∧ (A+A).card = n} := by
  unfold sumsetMin
  congr 1
  ext n
  constructor
  · rintro ⟨A,ha,h,rfl⟩
    exact ⟨A,ha,(diagonal_iff_nu ha hb).mp h,rfl⟩
  · rintro ⟨A,ha,h,rfl⟩
    exact ⟨A,ha,(diagonal_iff_nu ha hb).mpr h,rfl⟩

theorem prime_three : m 3 = 3 ∧ sumsetMin 3 3 = 3 := by
  obtain ⟨A,hc,h2,h⟩ := prime_spec 3 (by decide) le_rfl
  have hA : A.Nonempty := card_pos.mp (by omega)
  have ho : Odd (Nat.card (ZMod 3)) := by rw [Nat.card_zmod]; exact ⟨1,rfl⟩
  have h3 := h.three_le_card hA ho
  obtain ⟨B,_,_,hb⟩ := sumsetMin_spec (by decide : 2 ≤ 3) (le_refl 3)
  have hB := (card_le_univ (B+B)).trans (ZMod.card _).le
  have hm := m_le_ternary 3 (by decide) le_rfl
  omega

end
end Green27
