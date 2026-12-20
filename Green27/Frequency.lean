import Green27.Plant

/-! The frequent-output difference sets of Section 5.1. -/

open Finset Real
open scoped Pointwise

namespace Green27.Walk

noncomputable section

variable {L P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def Law.flat (α : Type*) [Fintype α] [Nonempty α] : Law α where
  p _ := (Fintype.card α : ℝ)⁻¹
  positive _ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  total := by simp [nsmul_eq_mul, Fintype.card_ne_zero]

lemma flat_mean (J : Finset L) [Nonempty J] (X : L → P) (p : Law P) (x : P) :
    (Law.flat J).mean (fun j => p.hit (X j.val) x) =
      ((J.filter (fun j => X j = x)).card : ℝ) * ((J.card : ℝ)⁻¹ * (p.p x)⁻¹) := by
  simp only [Law.mean, Law.flat, Law.hit, Fintype.card_coe, univ_eq_attach]
  rw [sum_attach J (fun j => (J.card : ℝ)⁻¹ * (if X j = x then (p.p x)⁻¹ else 0))]
  simp only [mul_ite, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul]

lemma uniform_bound (J : Finset L) [Nonempty J] [Nonempty P] (X : L → P)
    (C k : ℕ)
    (h : ∀ x, (J.filter (fun j => X j = x)).card * Fintype.card P ≤ C * k * J.card) (x : P) :
    (Law.flat J).mean (fun j => (Law.flat P).hit (X j.val) x) ≤ (C : ℝ) * k := by
  have hj : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (by
    rw [← Fintype.card_coe]; exact Fintype.card_pos)
  rw [flat_mean]
  simp only [Law.flat, inv_inv]
  rw [← mul_assoc, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hj]
  exact_mod_cast h x

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

structure SingleRows (v : P → G) (u : Q → G) (F : Finset G) (δ : G)
    (k C : ℕ) (J : Finset L) (X : L → P) (Y : L → Q) : Prop where
  nonempty : J.Nonempty
  identity : ∀ j ∈ J, δ - (u (Y j) - v (X j)) ∈ F
  negative : ∀ x, (J.filter (fun j => X j = x)).card * Fintype.card P ≤ C * k * J.card
  positive : ∀ y, (J.filter (fun j => Y j = y)).card * Fintype.card Q ≤ C * k * J.card

variable {v : P → G} {u : Q → G} {F : Finset G} {δ : G} {k C : ℕ}

omit [DecidableEq G] in
lemma SingleRows.rows [Nonempty P] [Nonempty Q] {J : Finset L} {X : L → P} {Y : L → Q}
    (h : SingleRows v u F δ k C J X Y) (hk : 1 ≤ k) (hC : 1 ≤ C) :
    Nonempty (Rows J (Law.flat P) (Law.flat Q) Law.unit v u (fun _ => 0) k C F δ) := by
  let _ : Nonempty J := h.nonempty.to_subtype
  exact ⟨Rows.single (Law.flat J) (fun j => X j.val) (fun j => Y j.val) hk (by exact_mod_cast hC)
    (fun j => h.identity j.val j.property) (uniform_bound J X C k h.negative)
    (uniform_bound J Y C k h.positive)⟩

def SignedSingle (L : Type*) (v : P → G) (u : Q → G) (F : Finset G)
    (δ : G) (k C : ℕ) : Prop :=
  ∃ (J : Finset L) (X : L → P) (Y : L → Q),
    SingleRows v u F δ k C J X Y ∨ SingleRows v u F (-δ) k C J X Y

theorem single_cover [Nonempty P] [Nonempty Q]
    (A D F : Finset G) (t w N c C : ℕ)
    (hw : 2 ≤ w) (ht : w ≤ t) (hC : 1 ≤ C) (hN : N ≤ c * w^c * t)
    (hA : 0 ∈ A) (hD : D ⊆ A - A)
    (hv : ∀ x, v x ∈ A) (hu : ∀ y, u y ∈ A)
    (hF : 0 ∈ F) (hsym : ∀ f ∈ F, -f ∈ F)
    (ins : ∀ d ∈ D, d ≠ 0 → SignedSingle L v u F d ⌈(t : ℝ)/w⌉₊ C)
    (scale : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      log (k • A).card ≤ log (t • A).card * √((k : ℝ)/t)) :
    ∃ (Z : Finset G) (l : ℕ),
      N • D ⊆ Z + l • F ∧
      log Z.card ≤ 4 * (3 * (budget c C : ℝ) + 1)^2 *
        log (t • A).card * (1 + log w)^2 / √(w : ℝ) ∧
      l ≤ w^(6 * budget c C + 2*c) * t := by
  classical
  have hk : 1 ≤ ⌈(t : ℝ) / w⌉₊ := Nat.ceil_pos.mpr (div_pos
    (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast (show 0 < w by omega)))
  have hex : ∀ d : G, ∃ J : Finset L, d ∈ D → d ≠ 0 →
      Nonempty (Rows J (Law.flat P) (Law.flat Q) Law.unit v u (fun _ => 0) ⌈(t : ℝ)/w⌉₊ C F d) ∨
      Nonempty (Rows J (Law.flat P) (Law.flat Q) Law.unit v u (fun _ => 0) ⌈(t : ℝ)/w⌉₊ C F (-d)) := by
    intro d
    by_cases h : d ∈ D ∧ d ≠ 0
    · obtain ⟨J,X,Y,hJ⟩ := ins d h.1 h.2
      exact ⟨J, fun _ _ => hJ.imp (fun e => e.rows hk hC) (fun e => e.rows hk hC)⟩
    · exact ⟨∅, fun hd hn => (h ⟨hd, hn⟩).elim⟩
  choose J hJ using hex
  exact plant_bound (ω := fun d => ↥(J d)) A D F t w N c C hw ht (by exact_mod_cast hC)
    hN hA hD hv hu (fun _ => hA) hF hsym hJ scale

variable [Fintype L] [DecidableEq L]
abbrev Table (L : Type*) := L → L → Bool → L

def partners (I : Finset L) (table : Table L) (i u : L) : Finset L :=
  (I.erase i).filter (fun j => table i j true = u ∨ table i j false = u)

def companion (table : Table L) (i u j : L) : L :=
  if table i j true = u then table i j false else table i j true

def pairRows (I : Finset L) (table : Table L) (i u v : L) : Finset L :=
  (I.erase i).filter (fun j =>
    (table i j true = u ∧ table i j false = v) ∨ (table i j false = u ∧ table i j true = v))

/-- The table after bounding the number of preimages of each output pair.
A fixed first input suffices for both estimates below. -/
structure TableBounds (I : Finset L) (x : L → G) (table : Table L) (E : Finset G) : Prop where
  equation : ∀ i ∈ I, ∀ j ∈ I.erase i, x i + x j -
    (x (table i j true) + x (table i j false)) ∈ E
  preimages : ∀ i ∈ I, ∀ u v, (pairRows I table i u v).card ≤ 4

variable {I : Finset L} {x : L → G} {table : Table L} {E : Finset G}

omit [Fintype L] [DecidableEq G] in
lemma TableBounds.companion_bound (h : TableBounds I x table E) {i : L} (hi : i ∈ I) (u v : L) :
    ((partners I table i u).filter (fun j => companion table i u j = v)).card ≤ 4 := by
  apply le_trans _ (h.preimages i hi u v)
  apply card_le_card
  intro j hj
  obtain ⟨hj, hcomp⟩ := mem_filter.mp hj
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
  apply mem_filter.mpr
  refine ⟨h₁, ?_⟩
  unfold companion at hcomp
  split at hcomp
  · exact Or.inl ⟨by assumption, hcomp⟩
  · exact Or.inr ⟨h₂.resolve_left (by assumption), hcomp⟩

omit [Fintype L] [DecidableEq G] in
lemma TableBounds.companion_row (h : TableBounds I x table E) {i : L} (hi : i ∈ I)
    (u j : L) (hj : j ∈ partners I table i u) :
    x i - x u - (x (companion table i u j) - x j) ∈ E := by
  obtain ⟨hm, he⟩ := mem_filter.mp hj
  have e := h.equation i hi j hm
  unfold companion
  split
  · rename_i h'
    rw [h'] at e
    convert e using 1
    abel
  · rename_i h'
    rw [he.resolve_left h'] at e
    convert e using 1
    abel

/-- Unsigned differences with frequency in [q K²/t, 2q K²/t). -/
def band (I : Finset L) (x : L → G) (table : Table L) (K t q : ℕ) : Finset G :=
  ((I ×ˢ univ).filter (fun a => q * K^2 ≤ (partners I table a.1 a.2).card * t ∧
    (partners I table a.1 a.2).card * t < 2 * q * K^2)).image (fun a => x a.1 - x a.2)

def signed (B : Finset G) : Finset G := insert 0 (B ∪ -B)

lemma list_length_ge {w t : ℕ} (hw : 2 ≤ w) :
    t ≤ w * ⌈(t : ℝ) / w⌉₊ := by
  have h : (t : ℝ) ≤ (⌈(t : ℝ) / w⌉₊ : ℝ) * w :=
    (div_le_iff₀ (by exact_mod_cast (show 0 < w by omega))).mp (Nat.le_ceil _)
  rw [mul_comm]
  exact_mod_cast h

lemma TableBounds.single {K t q : ℕ} (h : TableBounds I x table E)
    (hM : Fintype.card L ≤ 3 * K^2) (hw : 2 ≤ q)
    (hd : δ ∈ band I x table K t q) :
    ∃ (J : Finset L) (Y : L → L),
      SingleRows x x E δ ⌈(t : ℝ)/q⌉₊ 12 J id Y := by
  obtain ⟨⟨i,u⟩, hmem, rfl⟩ := mem_image.mp hd
  obtain ⟨hI, hq, _⟩ := mem_filter.mp hmem
  have hi : i ∈ I := (mem_product.mp hI).1
  let J := partners I table i u
  let k := ⌈(t : ℝ) / q⌉₊
  have hm : K^2 ≤ k * J.card := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < q)
    exact hq.trans ((Nat.mul_le_mul_left J.card (list_length_ge hw)).trans (by
      exact le_of_eq (by unfold k; ring)))
  have hj : 0 < J.card := by
    have hm' : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨i⟩
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hm
    omega
  have line : ∀ n : ℕ, n ≤ 4 → n * Fintype.card L ≤ 12*k*J.card := by
    intro n hn
    calc
      _ ≤ 4 * (3 * K^2) := Nat.mul_le_mul hn hM
      _ ≤ 4 * (3 * (k * J.card)) := by omega
      _ = _ := by ring
  refine ⟨J, companion table i u, card_pos.mp hj, h.companion_row hi u, ?_, ?_⟩
  · intro a
    apply line
    have hb : (J.filter (fun j => id j = a)).card ≤ 1 :=
      card_le_one.mpr fun j hj j' hj' =>
        (show j = a from (mem_filter.mp hj).2).trans (mem_filter.mp hj').2.symm
    exact hb.trans (by decide)
  · intro b
    exact line _ (h.companion_bound hi u b)

/-- Section 5.1. The same reference alphabet works for both signs and every
nonzero difference of the frequency band. -/
theorem frequent_cover [Nonempty L] (A : Finset G) (K t q N c : ℕ)
    (h : TableBounds I x table E) (hM : Fintype.card L ≤ 3 * K^2)
    (hw : 2 ≤ q) (ht : q ≤ t) (hN : N ≤ c * q^c * t)
    (hA : 0 ∈ A) (hx : ∀ j, x j ∈ A)
    (hE : 0 ∈ E) (hsym : ∀ f ∈ E, -f ∈ E)
    (scale : ∀ k : ℕ, 1 ≤ k → k ≤ t →
      log (k • A).card ≤ log (t • A).card * √((k : ℝ)/t)) :
    ∃ (Z : Finset G) (l : ℕ),
      N • signed (band I x table K t q) ⊆ Z + l • E ∧
      log Z.card ≤ 4 * (3 * (budget c 12 : ℝ) + 1)^2 *
        log (t • A).card * (1 + log q)^2 / √(q : ℝ) ∧
      l ≤ q^(6 * budget c 12 + 2*c) * t := by
  have hd : signed (band I x table K t q) ⊆ A - A := by
    intro d hd
    rcases mem_insert.mp hd with rfl | hde
    · simpa using sub_mem_sub hA hA
    rcases mem_union.mp hde with he | he
    · obtain ⟨⟨i,u⟩, _, rfl⟩ := mem_image.mp he
      exact sub_mem_sub (hx i) (hx u)
    · obtain ⟨b,hb,rfl⟩ := mem_neg.mp he
      obtain ⟨⟨i,u⟩, _, rfl⟩ := mem_image.mp hb
      rw [neg_sub]
      exact sub_mem_sub (hx u) (hx i)
  have hi : ∀ d ∈ signed (band I x table K t q), d ≠ 0 →
      SignedSingle L x x E d ⌈(t : ℝ)/q⌉₊ 12 := by
    intro d hd hn
    rcases mem_union.mp ((mem_insert.mp hd).resolve_left hn) with he | he
    · obtain ⟨J,Y,hJ⟩ := h.single hM hw he
      exact ⟨J,id,Y,Or.inl hJ⟩
    · obtain ⟨b,hb,rfl⟩ := mem_neg.mp he
      obtain ⟨J,Y,hJ⟩ := h.single hM hw hb
      exact ⟨J,id,Y,Or.inr (by rw [neg_neg]; exact hJ)⟩
  simpa using single_cover A _ E t q N c 12 hw ht (by decide) hN hA hd hx hx hE hsym hi scale

end

end Green27.Walk

