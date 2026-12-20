import Green27.Frequency

/-! Conversion of the mixed rows of Sections 5.4 and 5.5 into random rows. -/

open Finset Real
open scoped Pointwise

namespace Green27.Walk

noncomputable section

variable {L : Type*} [DecidableEq L] {I : Finset L} {table : Table L}

/-- The chosen order of the outputs on a subset of one input's partners. -/
structure Oriented (I : Finset L) (table : Table L) (i : L) (J : Finset L)
    (U V : L → L) : Prop where
  input : i ∈ I
  valid : J ⊆ I.erase i
  order : ∀ j ∈ J, (table i j true = U j ∧ table i j false = V j) ∨
    (table i j false = U j ∧ table i j true = V j)

variable {G : Type*} [AddCommGroup G] {x : L → G} {E : Finset G} {i : L}
  {J : Finset L} {U V : L → L}

lemma Oriented.error (o : Oriented I table i J U V) (h : TableBounds I x table E)
    {j : L} (hj : j ∈ J) : x i + x j - (x (U j) + x (V j)) ∈ E := by
  have he := h.equation i o.input j (o.valid hj)
  rcases o.order j hj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rwa [h₁,h₂] at he
  · rwa [h₁,h₂,add_comm (x (V j))] at he

/-- A fixed second output and a first output drawn from B allow at most
four choices of partner per member of B. -/
lemma Oriented.fiber (o : Oriented I table i J U V) (h : TableBounds I x table E)
    (B : Finset L) (b : L) {J' : Finset L} (hj : J' ⊆ J)
    (hu : ∀ j ∈ J', U j ∈ B) (hv : ∀ j ∈ J', V j = b) :
    J'.card ≤ 4 * B.card := by
  apply card_le_mul_card_image_of_maps_to hu 4
  intro a _
  apply le_trans _ (h.preimages i o.input a b)
  apply card_le_card
  intro j hm
  obtain ⟨hm, ha⟩ := mem_filter.mp hm
  apply mem_filter.mpr
  refine ⟨o.valid (hj hm), ?_⟩
  rw [← ha, ← hv j hm]
  exact o.order j (hj hm)

lemma partner_card_one (J : Finset L) (a : L) : (J.filter (fun j => j = a)).card ≤ 1 :=
  card_le_one.mpr fun _ hj _ hj' => (mem_filter.mp hj).2.trans (mem_filter.mp hj').2.symm

variable [Fintype L] [DecidableEq G] {R B : Finset L} {O : Finset G}

private lemma reduce_card {a q f z t r : ℕ} (hw : 2 ≤ z) (hq : 0 < q)
    (ha : a * q^3 ≤ 24 * (t*r)) (hz : r*z ≤ f*q^3) :
    a ≤ 24 * ⌈(t : ℝ)/z⌉₊ * f := by
  let k := ⌈(t : ℝ)/z⌉₊
  apply le_of_mul_le_mul_right _ (pow_pos hq 3)
  calc
    _ ≤ _ := ha
    _ ≤ 24 * (z*k*r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (list_length_ge hw))
    _ = 24 * k * (r*z) := by ring
    _ ≤ 24 * k * (f*q^3) := Nat.mul_le_mul_left _ hz
    _ = _ := by unfold k; ring

/-- At level z the repeated output group B supplies the single positive
letter in the smaller alphabet R. The two numerical size conditions are the
bounds on the alphabet size and on the subdivided group size in Section 5.4. -/
lemma mixed_rows (h : TableBounds I x table E) (Y : L → R)
    (o : Oriented I table i J U (fun j => (Y j).val))
    (y : L) (hu : ∀ j ∈ J, U j ∈ B) (ho : ∀ b ∈ B, x b - x y ∈ O)
    {q z t r : ℕ} (hw : 2 ≤ z) (hq : 0 < q) (hr : 0 < r)
    (hR : R.card ≤ 3*r) (hB : B.card * q^3 ≤ 2*t)
    (hM : Fintype.card L * q^3 ≤ 3 * (t*r)) (hz : r*z ≤ J.card*q^3) :
    SingleRows x (fun a : R => x a.val) (E+O) (x i - x y) ⌈(t : ℝ)/z⌉₊ 24 J id Y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos : 0 < J.card*q^3 := lt_of_lt_of_le (Nat.mul_pos hr (by omega)) hz
    exact card_pos.mp (Nat.pos_of_mul_pos_right hpos)
  · intro j hj
    convert add_mem_add (o.error h hj) (ho _ (hu j hj)) using 1
    simp only [id]
    abel
  · intro a
    apply reduce_card hw hq _ hz
    rw [mul_assoc]
    apply le_trans (Nat.mul_le_mul (partner_card_one J a) hM)
    omega
  · intro b
    have hf : (J.filter (fun j => Y j = b)).card ≤ 4 * B.card := by
      apply o.fiber h B b.val (filter_subset _ _)
      · exact fun j hj => hu j (mem_filter.mp hj).1
      · exact fun j hj => congrArg Subtype.val (mem_filter.mp hj).2
    apply reduce_card hw hq _ hz
    rw [Fintype.card_coe, mul_right_comm]
    have hb : (J.filter (fun j => Y j = b)).card * q^3 ≤ 4 * (2*t) :=
      (Nat.mul_le_mul_right _ hf).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hB)
    exact (Nat.mul_le_mul hb hR).trans (le_of_eq (by ring))

/-- Any family of the high-frequency mixed differences satisfies (15).
O contains all the offsets of the chosen groups at levels q ≥ z. -/
theorem mixed_cover [Nonempty L] (R : Finset L) [Nonempty R] (A D O : Finset G)
    (t z N c r : ℕ) (h : TableBounds I x table E)
    (hw : 2 ≤ z) (ht : z ≤ t) (hN : N ≤ c * z^c * t)
    (hr : 0 < r) (hR : R.card ≤ 3*r)
    (hA : 0 ∈ A) (hx : ∀ j, x j ∈ A) (hF : 0 ∈ E+O) (hsym : ∀ f ∈ E+O, -f ∈ E+O)
    (rows : ∀ d ∈ D, d ≠ 0 →
      ∃ (i y : L) (q : ℕ) (B J : Finset L) (U : L → L) (Y : L → R),
        (d = x i - x y ∨ -d = x i - x y) ∧ Oriented I table i J U (fun j => (Y j).val) ∧
        (∀ j ∈ J, U j ∈ B) ∧ (∀ b ∈ B, x b - x y ∈ O) ∧ z ≤ q ∧
        B.card * q^3 ≤ 2*t ∧ Fintype.card L * q^3 ≤ 3 * (t*r) ∧ r*z ≤ J.card*q^3)
    (scale : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      log (k • A).card ≤ log (t • A).card * √((k : ℝ)/t)) :
    ∃ (Z : Finset G) (l : ℕ),
      N • D ⊆ Z + l • (E+O) ∧
      log Z.card ≤ 4 * (3 * (budget c 24 : ℝ) + 1)^2 *
        log (t • A).card * (1 + log z)^2 / √(z : ℝ) ∧
      l ≤ z^(6 * budget c 24 + 2*c) * t := by
  have hd : D ⊆ A - A := by
    intro d hd
    by_cases hn : d = 0
    · simpa [hn] using sub_mem_sub hA hA
    obtain ⟨i,y,_,_,_,_,_,he,_⟩ := rows d hd hn
    rcases he with he | he
    · rw [he]; exact sub_mem_sub (hx i) (hx y)
    · rw [← neg_neg d, he, neg_sub]; exact sub_mem_sub (hx y) (hx i)
  have hi : ∀ d ∈ D, d ≠ 0 →
      SignedSingle L x (fun b : R => x b.val) (E+O) d ⌈(t : ℝ)/z⌉₊ 24 := by
    intro d hd hn
    obtain ⟨i,y,q,B,J,U,Y,he,o,hu,ho,hq,hB,hM,hz⟩ := rows d hd hn
    have H := mixed_rows h Y o y hu ho hw (by omega : 0 < q) hr hR hB hM hz
    refine ⟨J,id,Y,?_⟩
    rcases he with he | he
    · exact Or.inl (by rw [he]; exact H)
    · exact Or.inr (by rw [he]; exact H)
  simpa using single_cover A D (E+O) t z N c 24 hw ht (by decide) hN hA hd hx
    (fun b : R => hx b.val) hF hsym hi scale

end

end Green27.Walk

