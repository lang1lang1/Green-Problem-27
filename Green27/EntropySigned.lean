import Green27.EntropySumset
import Green27.Frequency

/-! Counting positive and negative summands separately. -/

open Finset Real
open scoped Pointwise
noncomputable section
namespace Green27.Entropy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {n u s : ℕ} {𝓑 : Finset (Finset G)}

def partialSums (A : Finset G) (n : ℕ) := (range (n+1)).biUnion fun i => i • A

lemma partial_zero (A : Finset G) (n : ℕ) : 0 ∈ partialSums A n :=
  mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), by simp⟩

lemma partial_step {x y : G} (hx : x ∈ partialSums A n) (hy : y ∈ insert 0 A) :
    x+y ∈ partialSums A (n+1) := by
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp hx
  have hle := mem_range.mp hi
  rcases mem_insert.mp hy with rfl | hA
  · rw [add_zero]
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), h⟩
  · refine mem_biUnion.mpr ⟨i+1, mem_range.mpr (by omega), ?_⟩
    rw [succ_nsmul]
    exact add_mem_add h hA

lemma signed_subset (A : Finset G) (n : ℕ) :
    n • Walk.signed A ⊆ partialSums A n - partialSums A n := by
  induction n with
  | zero =>
    intro x hx
    have hx' : x = 0 := by simpa using hx
    exact mem_sub.mpr ⟨0,partial_zero A _,0,partial_zero A _,by simp [hx']⟩
  | succ n ih =>
    rw [succ_nsmul]
    intro x hx
    obtain ⟨y, hy,z,hz,rfl⟩ := mem_add.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp (ih hy)
    have h0 : (0:G) ∈ insert 0 A := mem_insert_self _ _
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_sub.mpr ⟨_, partial_step ha h0, _, partial_step hb h0, by abel⟩
    rcases mem_union.mp hz with h | h
    · exact mem_sub.mpr ⟨_, partial_step ha (mem_insert_of_mem h), _, partial_step hb h0, by abel⟩
    · obtain ⟨v,hv,rfl⟩ := mem_neg.mp h
      exact mem_sub.mpr ⟨_, partial_step ha h0, _, partial_step hb (mem_insert_of_mem hv), by abel⟩

structure SignedLayer (A : Finset G) (n u s : ℕ) (𝓑 : Finset (Finset G)) : Prop extends Layer A u s 𝓑 where
  length : u ≤ n
  compare : E (Walk.signed A) n ≤ 2 * (log ((n:ℝ)+1) + E A u)

theorem signed_layer [Finite G] (A : Finset G) (ha : A.Nonempty) (n : ℕ) :
    ∃ u s 𝓑, SignedLayer A n u s 𝓑 := by
  obtain ⟨u,hu,hmax⟩ := (range (n+1)).exists_max_image (fun i => (i • A).card)
    ⟨0, mem_range.mpr (by omega)⟩
  obtain ⟨s,B,hB⟩ := exists_layer A ha u
  refine ⟨u,s,B,hB,Nat.le_of_lt_succ (mem_range.mp hu),?_⟩
  have hcard : (partialSums A n).card ≤ (n+1) * (u • A).card := by
    apply card_biUnion_le.trans
    have h := sum_le_sum (s := range (n+1)) (fun i hi => hmax i hi)
    simpa only [sum_const,smul_eq_mul,card_range] using h
  have hfull := (card_le_card (signed_subset A n)).trans
    (card_sub_le.trans (Nat.mul_le_mul hcard hcard))
  rw [← sq] at hfull
  have hpos : 0 < ((n • Walk.signed A).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul (show (Walk.signed A).Nonempty from
      ⟨0,mem_insert_self _ _⟩)))
  have hpos' : 0 < ((u • A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha.nsmul)
  have h := log_le_log hpos (Nat.cast_le.mpr hfull)
  push_cast at h
  rw [log_pow, log_mul (by positivity) hpos'.ne'] at h
  simpa only [E,Nat.cast_ofNat] using h

/-- The two signs each require one copy of the entropy bound. -/
theorem SignedLayer.estimate {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (h : SignedLayer A n u s 𝓑) (ha : A.Nonempty)
    (P : Walk.Law Ω) (X W : Ω → Finset G) (Y : Ω → α)
    (Z U : Ω → G) (readOut : α → G)
    (hx : ∀ ω, X ω ∈ 𝓑) (hunif : ∀ ω, mass P X (X ω) = ((𝓑.card:ℝ))⁻¹)
    {k : ℕ} (hw : ∀ ω, W ω ⊆ X ω ∧ (W ω).card = k)
    (F : Finset G) (hu : ∀ ω, U ω ∈ F)
    (he : ∀ ω, (∑ x ∈ X ω, x) = readOut (Y ω) - Z ω + U ω) :
    E (Walk.signed A) n ≤
      2 * (2 * log ((n:ℝ)+1) + n * log 2 + E A k + condInfo P X Y W + H P Z + log F.card) := by
  have hu' := h.toLayer.sumset_entropy ha P X W Y Z U readOut hx hunif hw F hu he
  have hl : (u:ℝ) ≤ n := by exact_mod_cast h.length
  have hlog := log_le_log (by positivity : 0 < (u:ℝ)+1) (add_le_add hl (le_refl 1))
  have hlog2 := mul_le_mul_of_nonneg_right hl (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hc := h.compare
  unfold E at hc ⊢
  linarith only [hc, hlog2, hlog, hu']

end Green27.Entropy
