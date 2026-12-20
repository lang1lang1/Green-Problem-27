import Green27.Walk

/-!
For each coefficient 2^j, combine the terms left by loops with those left
by reverse moves at coefficient 2^(j−1). This starts just one new list
per round. The endpoint sets and the error length are independent of the
particular difference sequence.
-/

open Finset
open scoped Pointwise

namespace Green27.Walk

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def count : List (List G) → ℕ
  | [] => 0
  | a :: as => a.length + count as

private def weighted : List (List G) → G
  | [] => 0
  | a :: as => a.sum + 2 • weighted as

private def groups (D : Finset G) (xs : List (List G)) : Prop :=
  ∀ a ∈ xs, ∀ x ∈ a, x ∈ D

private def digits (T : Finset G) : ℕ → Finset G
  | 0 => 0
  | n+1 => T + (digits T n).image (fun z => 2 • z)

private def endpoints (T : Finset G) : ℕ → Finset G
  | 0 => 0
  | n+1 => endpoints T n + digits (T - T) (n+1)

private lemma digits_card (T : Finset G) (n : ℕ) : (digits T n).card ≤ T.card ^ n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits, pow_succ']
    exact card_add_le.trans (Nat.mul_le_mul_left _ (card_image_le.trans ih))

private lemma endpoints_card (T : Finset G) (n : ℕ) :
    (endpoints T n).card ≤ T.card ^ (n * (n+1)) := by
  induction n with
  | zero => simp [endpoints]
  | succ n ih =>
    rw [endpoints]
    apply card_add_le.trans
    have h : (digits (T - T) (n+1)).card ≤ (T.card ^ 2) ^ (n+1) := by
      apply (digits_card _ _).trans
      exact Nat.pow_le_pow_left (by rw [sq]; exact card_sub_le) _
    apply (Nat.mul_le_mul ih h).trans
    rw [← pow_mul, ← pow_add]
    exact le_of_eq (congrArg (T.card ^ ·) (by ring))

private lemma list_mem {F : Finset G} {e : List G} (he : ∀ z ∈ e, z ∈ F) :
    e.sum ∈ e.length • F := by
  induction e with
  | nil => simp
  | cons z e ih =>
    rw [List.forall_mem_cons] at he
    rw [List.length_cons, add_comm, add_nsmul, one_nsmul, List.sum_cons]
    exact add_mem_add he.1 (ih he.2)

private lemma finite_error {F : Finset G} (hz : 0 ∈ F) {e : List G} (he : ∀ z ∈ e, z ∈ F)
    {m n r : ℕ} (hn : e.length ≤ n) {f : G} (hf : f ∈ (2^r * m) • F) :
    e.sum + 2 • f ∈ (2^(r+1) * (n+m)) • F := by
  have hh : 2 • f ∈ (2^(r+1) * m) • F := by
    rw [pow_succ, mul_right_comm, mul_nsmul]
    exact nsmul_mem_nsmul hf
  rw [Nat.mul_add, add_nsmul]
  apply add_mem_add _ hh
  exact nsmul_subset_nsmul (Subset.refl _) hz (hn.trans
    (Nat.le_mul_of_pos_left n (pow_pos (by decide) _))) (list_mem he)

variable {Ω : Type*} [Fintype Ω]

private lemma one_round (π : Law Ω) (S : Ω → G) (D F T : Finset G)
    (ρ : ℝ) (hS : ∀ x, S x ∈ T) (hF : 0 ∈ F) (hsym : ∀ f ∈ F, -f ∈ F)
    (flow : ∀ δ ∈ D, Nonempty (Flow π S (↑F) δ ρ)) (xs : List (List G)) (hx : groups D xs) :
    ∃ ys : List (List G), ys.length = xs.length + 1 ∧ groups D ys ∧
      (count ys : ℝ) ≤ (1 - ρ) * count xs ∧
      ∃ t ∈ digits (T - T) xs.length, ∃ f ∈ (2^xs.length * count xs) • F,
        weighted xs = t + weighted ys + f := by
  induction xs with
  | nil =>
    refine ⟨[[]], rfl, ?_, ?_, 0, ?_, 0, ?_, ?_⟩ <;> simp [groups, count, digits, weighted]
  | cons d ds ih =>
    unfold groups at hx
    rw [List.forall_mem_cons] at hx
    obtain ⟨ys, hl, hy, hc, t, ht, f, hf, hw⟩ := ih hx.2
    obtain ⟨x, y, a, b, e, ha, hb, he, hk, hn, hd⟩ := telescope π S (↑F) ρ hsym d
      (fun z hz => flow z (hx.1 z hz))
    cases ys with
    | nil => simp at hl
    | cons u us =>
      refine ⟨a :: (b ++ u) :: us, ?_, ?_, ?_, S y - S x + 2 • t, ?_, e.sum + 2 • f, ?_, ?_⟩
      · simp only [List.length_cons] at hl ⊢; omega
      · unfold groups at hy ⊢
        rw [List.forall_mem_cons] at hy
        rw [List.forall_mem_cons, List.forall_mem_cons]
        refine ⟨fun z hz => hx.1 z (ha z hz), ?_, hy.2⟩
        intro z hz
        exact (List.mem_append.mp hz).elim (fun h => hx.1 z (hb z h)) (hy.1 z)
      · simp only [count, List.length_append, Nat.cast_add] at hc ⊢
        linarith
      · rw [List.length_cons, digits]
        exact add_mem_add (sub_mem_sub (hS y) (hS x)) (mem_image_of_mem _ ht)
      · exact finite_error hF he hn hf
      · simp only [weighted, hd, hw, List.sum_append, two_nsmul] at *
        abel

private lemma rounds (π : Law Ω) (S : Ω → G) (D F T : Finset G)
    (ρ : ℝ) (hS : ∀ x, S x ∈ T) (hF : 0 ∈ F) (hsym : ∀ f ∈ F, -f ∈ F)
    (flow : ∀ δ ∈ D, Nonempty (Flow π S (↑F) δ ρ))
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (ds : List G) (hd : ∀ z ∈ ds, z ∈ D) (l : ℕ) :
    ∃ xs : List (List G), xs.length = l + 1 ∧ groups D xs ∧
      (count xs : ℝ) ≤ (1 - ρ)^l * ds.length ∧
      ∃ t ∈ endpoints T l, ∃ f ∈ (l * 2^l * ds.length) • F, ds.sum = t + weighted xs + f := by
  induction l with
  | zero =>
    refine ⟨[ds], rfl, ?_, ?_, 0, ?_, 0, ?_, ?_⟩ <;>
      simp [groups, count, endpoints, weighted]
    exact hd
  | succ l ih =>
    obtain ⟨xs, hl, hg, hc, t, ht, f, hf, hds⟩ := ih
    obtain ⟨ys, hl', hg', hc', u, hu, g, hh, hxs⟩ := one_round π S D F T ρ hS hF hsym flow xs hg
    rw [hl] at hl' hu hh
    refine ⟨ys, hl', hg', ?_, t + u, add_mem_add ht hu, f + g, ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact hc'.trans (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hρ'))
    · have hc1 : count xs ≤ ds.length := by
        have e : ((count xs : ℕ) : ℝ) ≤ ds.length := hc.trans
          (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (sub_nonneg.mpr hρ') (by linarith)))
        exact_mod_cast e
      rw [Nat.add_mul, one_mul, Nat.add_mul, add_nsmul]
      apply add_mem_add
      · exact nsmul_subset_nsmul (Subset.refl _) hF
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
            (Nat.le_succ l)))) hf
      · exact nsmul_subset_nsmul (Subset.refl _) hF (Nat.mul_le_mul_left _ hc1) hh
    · rw [hds, hxs]; abel

private lemma sum_diff {A D : Finset G} (hA : 0 ∈ A) (hD : D ⊆ A - A)
    {d : List G} (hd : ∀ z ∈ d, z ∈ D) {k : ℕ} (hk : d.length ≤ k) :
    d.sum ∈ (k • A) - (k • A) := by
  induction d generalizing k with
  | nil =>
    exact mem_sub.mpr ⟨0, zero_mem_nsmul hA, 0, zero_mem_nsmul hA, by simp⟩
  | cons z d ih =>
    rw [List.forall_mem_cons] at hd
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp (hD hd.1)
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨u, hu, v, hv, heq⟩ := mem_sub.mp (ih hd.2 (by simpa using hk))
      rw [add_comm k, add_nsmul, one_nsmul]
      exact mem_sub.mpr ⟨x + u, add_mem_add hx hu, y + v, add_mem_add hy hv,
        by rw [List.sum_cons, ← heq]; abel⟩

private lemma residual {A D : Finset G} (hA : 0 ∈ A) (hD : D ⊆ A - A)
    {xs : List (List G)} (hg : groups D xs) {k : ℕ} (hk : count xs ≤ k) :
    weighted xs ∈ digits ((k • A) - (k • A)) xs.length := by
  induction xs with
  | nil => simp [weighted, digits]
  | cons d ds ih =>
    unfold groups at hg
    rw [List.forall_mem_cons] at hg
    rw [count] at hk
    rw [weighted, List.length_cons, digits]
    exact add_mem_add (sum_diff hA hD hg.1 (by omega))
      (mem_image_of_mem _ (ih hg.2 (by omega)))

private lemma strip_zero {D : Finset G} (N : ℕ) {x : G} (hx : x ∈ N • D) :
    ∃ ds : List G, ds.length ≤ N ∧ (∀ z ∈ ds, z ∈ D ∧ z ≠ 0) ∧ ds.sum = x := by
  induction N generalizing x with
  | zero =>
    simp at hx
    exact ⟨[], by simp [hx]⟩
  | succ N ih =>
    rw [add_nsmul, one_nsmul] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    obtain ⟨ds, hlen, hd, rfl⟩ := ih hy
    by_cases h : z = 0
    · exact ⟨ds, hlen.trans (Nat.le_succ _), hd, by simp [h]⟩
    · refine ⟨z :: ds, by simpa, ?_, by simp [add_comm]⟩
      exact List.forall_mem_cons.mpr ⟨⟨hz, h⟩, hd⟩

/-- Finite covering estimate of Lemma 3.1 with an explicit number of rounds.
The hypothesis on insertions is needed in only one orientation of each
nonzero difference. Here T is the common set of possible state sums. -/
theorem cover (π : Law Ω) (S : Ω → G) (A D F T : Finset G)
    (M : ℝ) (hM : 1 ≤ M) (hA : 0 ∈ A) (hD : D ⊆ A - A)
    (hS : ∀ x, S x ∈ T) (hF : 0 ∈ F) (hsym : ∀ f ∈ F, -f ∈ F)
    (ins : ∀ δ ∈ D, δ ≠ 0 → Nonempty (Insertion π S (↑F) δ M) ∨
      Nonempty (Insertion π S (↑F) (-δ) M))
    (N k l : ℕ) (hl : (1 - 1 / (2 * M))^l * N ≤ k) :
    ∃ Z : Finset G, N • D ⊆ Z + (l * 2^l * N) • F ∧
      Z.card ≤ T.card ^ (l * (l+1)) * (k • A).card ^ (2 * (l+1)) := by
  have hm : 0 < M := by linarith
  let ρ := 1 / (2 * M)
  have hρ : 0 ≤ ρ := (div_pos zero_lt_one (mul_pos zero_lt_two hm)).le
  have hρ' : ρ ≤ 1 := by
    apply (div_le_iff₀ (mul_pos zero_lt_two hm)).mpr
    linarith
  have flow : ∀ δ ∈ D.erase 0, Nonempty (Flow π S (↑F) δ ρ) := by
    intro δ hδ
    obtain ⟨hn, hd⟩ := mem_erase.mp hδ
    rcases ins δ hd hn with ⟨⟨I⟩⟩ | ⟨⟨I⟩⟩
    · exact ⟨I.flow hm⟩
    · rw [← neg_neg δ]
      exact ⟨(I.flow hm).reverse hsym⟩
  refine ⟨endpoints T l + digits ((k • A) - (k • A)) (l+1), ?_, ?_⟩
  · intro x hx
    obtain ⟨ds, hn, hd, rfl⟩ := strip_zero N hx
    have hds : ∀ z ∈ ds, z ∈ D.erase 0 := fun z hz => mem_erase.mpr (hd z hz).symm
    obtain ⟨xs, hlen, hg, hc, t, ht, f, hf, heq⟩ :=
      rounds π S _ F T ρ hS hF hsym flow hρ hρ' ds hds l
    have hcount : count xs ≤ k := by
      have e : (count xs : ℝ) ≤ k := hc.trans
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
          (pow_nonneg (sub_nonneg.mpr hρ') l)).trans hl)
      exact_mod_cast e
    have hw := residual hA ((erase_subset _ _).trans hD) hg hcount
    rw [hlen] at hw
    rw [heq]
    exact add_mem_add (add_mem_add ht hw)
      (nsmul_subset_nsmul (Subset.refl F) hF (Nat.mul_le_mul_left _ hn) hf)
  · apply card_add_le.trans
    apply Nat.mul_le_mul (endpoints_card T l)
    apply (digits_card _ _).trans
    rw [pow_mul, sq]
    exact Nat.pow_le_pow_left card_sub_le _

/-- When states consist of at most three lists, the exponent depends only
on the number of rounds, not on the number of requested differences. -/
theorem three_lists (π : Law Ω) (S : Ω → G) (A D F : Finset G) (N k l : ℕ)
    (M : ℝ) (hM : 1 ≤ M) (hA : 0 ∈ A) (hD : D ⊆ A - A)
    (hS : ∀ x, S x ∈ 3 • (k • A)) (hF : 0 ∈ F) (hsym : ∀ f ∈ F, -f ∈ F)
    (ins : ∀ δ ∈ D, δ ≠ 0 → Nonempty (Insertion π S (↑F) δ M) ∨
      Nonempty (Insertion π S (↑F) (-δ) M))
    (hl : (1 - 1 / (2 * M))^l * N ≤ k) :
    ∃ Z : Finset G, N • D ⊆ Z + (l * 2^l * N) • F ∧
      Z.card ≤ (k • A).card ^ ((3 * l + 2) * (l+1)) := by
  obtain ⟨Z, hZ, hc⟩ := cover π S A D F (3 • (k • A)) M hM hA hD hS hF hsym ins N k l hl
  refine ⟨Z, hZ, hc.trans ?_⟩
  have h : (3 • (k • A)).card ^ (l * (l+1)) ≤ ((k • A).card ^ 3) ^ (l * (l+1)) :=
    Nat.pow_le_pow_left card_nsmul_le _
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← pow_mul, ← pow_add]
  exact le_of_eq (congrArg ((k • A).card ^ ·) (by ring))

end Green27.Walk

