import Green27.GroupingRange
import Green27.Marks

/-! Common partners and repeated pairs of output groups (Section 5.3). -/

open Finset Real
open scoped Pointwise

namespace Green27.Grouping
open Green27.Walk

variable {L P : Type*} [DecidableEq L] [DecidableEq P]
  {I R J : Finset L} {table : Table L} {B : P → Finset L}
  {n lo hi K t : ℕ} {i : L} {Δ D : ℝ}

/-- A fixed input and a set of partners with both outputs in a small
collection of groups. Here n is the inverse square of the sampling rate,
rounded up. -/
structure Pool (I R : Finset L) (table : Table L) (B : P → Finset L)
    (n : ℕ) (i : L) (J : Finset L) (S : Finset P) : Prop where
  input : i ∈ R
  subset : J ⊆ I \ R
  many : I.card ≤ 200 * J.card
  few : S.card ≤ 2 * n
  covered : ∀ j ∈ J, ∀ b, ∃ a ∈ S, table i j b ∈ B a

def outputPair (table : Table L) (g : L → P) (i j : L) : Finset P :=
  {g (table i j true),g (table i j false)}

variable {g : L → P} {S : Finset P}

structure Trimmed (I R : Finset L) (table : Table L) (g : L → P) (Δ : ℝ)
    (n : ℕ) (i : L) (J : Finset L) : Prop where
  subset : J ⊆ I \ R
  many : 19 * I.card ≤ 200 * J.card
  usable : Usable I table Δ i J
  grouped : ∀ j ∈ J, ∀ b, table i j b ∈ I \ R
  pairs : ∀ p, (J.filter (fun j => outputPair table g i j = p)).card * n ≤ I.card

omit [DecidableEq L] [DecidableEq P] in
lemma heavy_count {α β : Type*} [DecidableEq β] (z : α → β) (A : Finset α)
    (m n : ℕ) (hm : 0 < m) (ha : A.card ≤ m) :
    ((A.image z).filter (fun p => m < (A.filter (fun j => z j = p)).card*n)).card ≤ n := by
  let E := (A.image z).filter (fun p => m < (A.filter (fun j => z j = p)).card*n)
  apply le_of_mul_le_mul_right _ hm
  calc
    E.card * m = ∑ _p ∈ E, m := by simp
    _ ≤ ∑ p ∈ E, (A.filter (fun j => z j = p)).card*n :=
      sum_le_sum fun _ hp => (mem_filter.mp hp).2.le
    _ = (A.filter (fun j => z j ∈ E)).card*n := by
      rw [← sum_mul,sum_card_fiberwise_eq_card_filter]
    _ ≤ n*m := by
      rw [mul_comm n]
      exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans ha)

theorem Both.trim (hi : i ∈ R) (hm : 0 < I.card)
    (hg : ∀ a ∈ I \ R, a ∈ B (g a)) (h : Both I (I \ R) table Δ i)
    (hn : ¬∃ i J S, Pool I R table B n i J S) :
    ∃ J, Trimmed I R table g Δ n i J := by
  obtain ⟨A,hsub,ha,hu,hboth⟩ := h
  let z := outputPair table g i
  let E := (A.image z).filter (fun p => I.card < (A.filter (fun j => z j = p)).card*n)
  have he : E.card ≤ n := heavy_count z A _ _ hm (card_le_card (hsub.trans sdiff_subset))
  let U := E.biUnion id
  have hU : U.card ≤ 2 * n := by
    calc
      _ ≤ ∑ p ∈ E, (id p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ E, 2 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
        exact (card_insert_le _ _).trans (by simp)
      _ ≤ _ := by simp; omega
  let A₀ := A.filter (fun j => z j ∈ E)
  let J := A.filter (fun j => z j ∉ E)
  have hgroup : ∀ j ∈ A, ∀ b, table i j b ∈ I \ R := by
    intro j hj b
    cases b
    · exact (hboth j hj).2
    · exact (hboth j hj).1
  have hA : 200 * A₀.card < I.card := by
    by_contra! hlarge
    refine hn ⟨i,A₀,U,hi,(filter_subset _ _).trans hsub,hlarge,hU,?_⟩
    intro j hj b
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    refine ⟨g (table i j b),mem_biUnion.mpr ⟨z j,hz,?_⟩,hg _ (hgroup j hj b)⟩
    cases b <;> simp [z,outputPair]
  have hcard : A₀.card + J.card = A.card := card_filter_add_card_filter_not _
  have hj : J ⊆ A := filter_subset _ _
  refine ⟨J,hj.trans hsub,by omega,hu.mono hj,fun _ ha => hgroup _ (hj ha),?_⟩
  intro p
  change (J.filter (fun j => z j = p)).card * n ≤ I.card
  rcases (J.filter (fun j => z j = p)).eq_empty_or_nonempty with h0 | ⟨a,ha⟩
  · simp [h0]
  obtain ⟨hja,heq⟩ := mem_filter.mp ha
  subst p
  obtain ⟨ha,hout⟩ := mem_filter.mp hja
  refine (Nat.mul_le_mul_right n (card_le_card (filter_subset_filter _ hj))).trans ?_
  exact le_of_not_gt fun hh => hout (mem_filter.mpr ⟨mem_image_of_mem z ha,hh⟩)

omit [DecidableEq P] in
lemma Pool.eligible [Fintype L] (h : Pool I R table B n i J S)
    (hr : Residue I R table K t lo) (ht : 0 < t)
    (he : D*t = (K:ℝ)^2) (hl : 10 ≤ lo) :
    ∀ u ∈ R, ∃ T ⊆ J, I.card ≤ 250*T.card ∧ Usable I table (((2^lo:ℕ):ℝ)*D) u T :=
  hr.pool ht he hl h.subset h.many

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype P]
  {x : L → G} {q : P → ℕ} {F : ℕ → Finset G} {y : P → L} {A : Finset G}

omit [DecidableEq P] in
lemma Pool.row (h : Pool I R table B n i J S) (hr : R ⊆ I)
    (ht : TableBounds I x table A)
    (hf : Family x (Ico lo hi) F I.card D q B y) (hz : ∀ j, 0 ∈ F j) :
    J.image x ⊆ 2 • S.image (x ∘ y) + {-x i} + A + 2 • higher (Ico lo hi) F lo := by
  apply image_subset_iff.mpr
  intro j hj
  have he : j ∈ I.erase i := by
    obtain ⟨hj,hn⟩ := mem_sdiff.mp (h.subset hj)
    exact mem_erase.mpr ⟨fun h' => hn (h'.symm ▸ h.input),hj⟩
  have h₁ (b : Bool) : ∃ a ∈ S, x (table i j b) - x (y a) ∈ higher (Ico lo hi) F lo := by
    obtain ⟨a,ha,hg⟩ := h.covered j hj b
    exact ⟨a,ha,hf.higher_offsets hz (mem_Ico.mp (hf.level a)).1 hg⟩
  obtain ⟨a,ha,h₀⟩ := h₁ true
  obtain ⟨b,hb,h₂⟩ := h₁ false
  rw [two_nsmul,two_nsmul]
  have hv := add_mem_add (add_mem_add (add_mem_add
    (add_mem_add (mem_image_of_mem (x ∘ y) ha) (mem_image_of_mem (x ∘ y) hb))
    (mem_singleton_self (-x i))) (ht.equation i (hr h.input) j he)) (add_mem_add h₀ h₂)
  simp only [Function.comp_apply] at hv
  convert hv using 1
  abel

omit [DecidableEq P] in
theorem Pool.cost (h : Pool I R table B n i J S) (hr : R ⊆ I)
    (ht : TableBounds I x table A)
    (hf : Family x (Ico lo hi) F I.card D q B y) (hz : ∀ j, 0 ∈ F j) (v : ℕ) :
    E (J.image x) v ≤ (2*n:ℕ) * log ((2*n+2*v+1:ℕ):ℝ) + E A v +
      ∑ j ∈ Ico lo hi, E (F j) (8*v) := by
  let Y := S.image (x ∘ y)
  have hY : Y.card ≤ 2*n := card_image_le.trans h.few
  have hlog : E Y (2*v) ≤ (2*n:ℕ) * log ((2*n+2*v+1:ℕ):ℝ) := by
    refine (mark_count _ _).trans (mul_le_mul (Nat.cast_le.mpr hY) ?_
      (log_natCast_nonneg _) (Nat.cast_nonneg _))
    exact log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
  have hs := nsmul_subset_nsmul_left (n := v) (h.row hr ht hf hz)
  have hall : ((Ico lo hi).filter (fun j => lo ≤ j)) = Ico lo hi :=
    filter_true_of_mem fun _ hj => (mem_Ico.mp hj).1
  rw [nsmul_add,nsmul_add,nsmul_add,← mul_nsmul,nsmul_singleton,
    ← mul_nsmul,higher,hall,smul_sum] at hs
  simp_rw [← mul_nsmul,show 4 * (2*v) = 8*v by ring] at hs
  refine (log_mono hs).trans ((log_add _ _).trans (add_le_add
    ((log_add _ _).trans (add_le_add ((log_add _ _).trans ?_) le_rfl)) (log_sum _ _)))
  simpa [E,Y] using hlog

end Green27.Grouping
