import Green27.GroupingConnection
import Green27.Tables

/-! Combining the direct counts for the two types of unassigned input. -/
open Finset Real
open scoped Pointwise
noncomputable section
namespace Green27
open Walk

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma signed_union_add {X B D R : Finset G} (hx : X ⊆ (B ∪ D) + R)
    (hr : -R = R) (hz : 0 ∈ R) : signed X ⊆ signed B + signed D + R := by
  have h (U : Finset G) : 0 ∈ signed U := mem_insert_self _ _
  have contains (z : G) (h' : z ∈ B ∪ D) :
      z ∈ signed B + signed D ∧ -z ∈ signed B + signed D := by
    rcases mem_union.mp h' with hb|hd
    · have hp : z ∈ signed B := mem_insert_of_mem (mem_union_left _ hb)
      have hm : -z ∈ signed B := mem_insert_of_mem (mem_union_right _ (neg_mem_neg hb))
      exact ⟨by simpa using add_mem_add hp (h D),by simpa using add_mem_add hm (h D)⟩
    · have hp : z ∈ signed D := mem_insert_of_mem (mem_union_left _ hd)
      have hm : -z ∈ signed D := mem_insert_of_mem (mem_union_right _ (neg_mem_neg hd))
      exact ⟨by simpa using add_mem_add (h B) hp,by simpa using add_mem_add (h B) hm⟩
  intro z hz'
  rcases mem_insert.mp hz' with rfl|hz'
  · simpa using add_mem_add (add_mem_add (h B) (h D)) hz
  rcases mem_union.mp hz' with hx'|hx'
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (hx hx')
    exact add_mem_add (contains a ha).1 hb
  · obtain ⟨x,hx1,rfl⟩ := mem_neg.mp hx'
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (hx hx1)
    rw [neg_add]
    exact add_mem_add (contains a ha).2 (hr ▸ neg_mem_neg hb)

theorem external_images {X B D R Z Y : Finset G} {s : Finset ℕ} {F : ℕ → Finset G}
    {N j l m : ℕ} (hx : X ⊆ signed B + signed D + R)
    (hZ : N • signed B ⊆ Z + l • (R + higher s F j))
    (hY : N • signed D ⊆ Y + m • (R + higher s F j))
    (hj : ∀ i ∈ s, j ≤ i) :
    E X N ≤ log Z.card + log Y.card + E R (l+m+N) + ∑ i ∈ s, E (F i) (4*(l+m)) := by
  have hu : N • X ⊆ Z + Y + (l+m+N) • R + ∑ i ∈ s, (4*(l+m)) • F i := by
    have h := nsmul_subset_nsmul_left (n:=N) hx
    rw [nsmul_add,nsmul_add] at h
    refine h.trans ((add_subset_add (add_subset_add hZ hY) (Subset.refl _)).trans (le_of_eq ?_))
    have he : (l+m) • higher s F j = ∑ i ∈ s, (4*(l+m)) • F i := by
      unfold higher
      rw [filter_true_of_mem hj, smul_sum]
      exact sum_congr rfl (fun i _ => (mul_nsmul _ _ _).symm)
    rw [← he,add_nsmul,add_nsmul,add_nsmul,nsmul_add,nsmul_add]
    simp only [add_assoc,add_left_comm,add_comm]
  exact (log_mono hu).trans ((log_add _ _).trans (add_le_add
    ((log_add _ _).trans (add_le_add (log_add _ _) le_rfl)) (log_sum _ _)))

/-- The two direct covers at the cutoff level. A single extra length
suffices at each primary level. -/
theorem direct_external {A X B D R Z Y : Finset G} {s : Finset ℕ} {F : ℕ → Finset G}
    {N j l m k t : ℕ} {H C : ℝ} (hx : X ⊆ signed B + signed D + R)
    (hZ : N • signed B ⊆ Z + l • (R + higher s F j))
    (hY : N • signed D ⊆ Y + m • (R + higher s F j))
    (hj : ∀ i ∈ s, j ≤ i)
    (hz : log Z.card ≤ H * E A t * psi j) (hy : log Y.card ≤ H * E A t * psi j)
    (hsmall : 2*H*psi j ≤ 1/4) (her : E R (l+m+N) ≤ t)
    (hc : 1 ≤ C) (ht : 1 ≤ t) (hk : t ≤ k) :
    E X N ≤ E A t/4 + C*t*(1+log ((k:ℝ)/t)) + 2*∑ i ∈ s, E (F i) (4*(l+m)) := by
  have hE : 0 ≤ E A t := log_natCast_nonneg _
  have hsum : 0 ≤ ∑ i ∈ s, E (F i) (4*(l+m)) := sum_nonneg (fun i _ => log_natCast_nonneg _)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hlog := log_nonneg ((one_le_div ht').mpr (show (t:ℝ) ≤ k by exact_mod_cast hk))
  have hcost : (t:ℝ) ≤ C*t*(1+log ((k:ℝ)/t)) :=
    (le_mul_of_one_le_left ht'.le hc).trans (le_mul_of_one_le_right
      (mul_nonneg (by linarith) ht'.le) (by linarith))
  exact (external_images hx hZ hY hj).trans (by
    linarith only [hz,hy,her,hcost,hsum,mul_le_mul_of_nonneg_right hsmall hE])

open Grouping

/-- Direct counts furnished by MixedPartners.direct and ungrouped_direct. -/
theorem external_of_direct {A X B D R : Finset G} {s : Finset ℕ} {F : ℕ → Finset G}
    {N j k t c : ℕ} {C : ℝ} (hx : X ⊆ (B ∪ D) + R) (hr : -R = R) (hz : 0 ∈ R)
    (hb : DirectBound A B (R + higher s F j) t j N c)
    (hd : DirectBound A D (R + higher s F j) t j N c)
    (hj : ∀ i ∈ s, j ≤ i) (hsmall : 2*directCost c * psi j ≤ 1/4)
    (her : E R (2 * ((2^j)^directDegree c*t) + N) ≤ t)
    (hc : 1 ≤ C) (ht : 1 ≤ t) (hk : t ≤ k) :
    ∃ e ≤ 8*((2^j)^directDegree c*t), E (signed X) N ≤
      E A t/4 + C*t*(1+log ((k:ℝ)/t)) + 2*∑ i ∈ s, E (F i) e := by
  obtain ⟨Z,l,hZ,hz',hl⟩ := hb
  obtain ⟨Y,m,hY,hy',hm⟩ := hd
  have he : E R (l+m+N) ≤ t := (log_mono (nsmul_subset_nsmul (Subset.refl R) hz
    (show l+m+N ≤ 2 * ((2^j)^directDegree c*t) + N by omega))).trans her
  exact ⟨4*(l+m),by omega,direct_external (signed_union_add hx hr hz) hZ hY hj hz' hy'
    hsmall he hc ht hk⟩

end Green27
