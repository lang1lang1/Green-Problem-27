import Green27.RoundBudget
import Green27.GroupingStage
import Green27.DeferredAll

/-! The terminal expressions for a grouped table. -/
open Finset Real
open scoped Pointwise
noncomputable section
namespace Green27
open Elimination Preparation Walk Grouping

def finalDegree : ℕ := (6+8+2*beta entryBound) + (directDegree 1 + 17)
def markAllowance : ℝ := 10^25 + 50*(height:ℝ)

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    {d : First A} {J t : ℕ} {C : ℝ}

lemma allowance_le (h : markAllowance ≤ C) : 4 ≤ C := by
  unfold markAllowance at h
  linarith [Nat.cast_nonneg (α:=ℝ) height]

private theorem combine_marks {S P : Finset G} {n : ℕ} (hC : markAllowance ≤ C)
    (hn : C ≤ n) (hs : (S.card:ℝ) ≤ (n:ℝ)^(0.49:ℝ))
    (hp : (P.card:ℝ) ≤ (10^23 + 4*(height:ℝ))*(n:ℝ)^(0.49:ℝ)) :
    let T := signed (S ∪ P)
    T.card ≤ n^2 ∧ (T.card:ℝ) ≤ C*(n:ℝ)^(0.49:ℝ) := by
  intro T
  have hc : 4 ≤ C := allowance_le hC
  have hn' : (1:ℝ) ≤ n := by linarith
  have hcnt : (T.card:ℝ) ≤ C*(n:ℝ)^(0.49:ℝ) := by
    have hu : T.card ≤ (S.card+P.card)+(S.card+P.card)+1 := by
      have ht := card_union_le (S ∪ P) (-(S ∪ P))
      rw [card_neg] at ht
      have hv := card_union_le S P
      exact (card_insert_le _ _).trans (by omega)
    have hv := Nat.cast_le (α:=ℝ) |>.mpr hu
    push_cast at hv
    have h1 := one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 0.49)
    unfold markAllowance at hC
    have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ (n:ℝ)^(0.49:ℝ) by positivity)
    linarith only [h1,h2,hv,hs,hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) height)
      (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (0.49:ℝ))]
  have he : (n:ℝ)^(0.49:ℝ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn' (show (0.49:ℝ) ≤ 1 by norm_num)
  refine ⟨?_,hcnt⟩
  have h := hcnt.trans (mul_le_mul hn he (by positivity) (by positivity))
  rw [sq]
  exact_mod_cast h

set_option maxRecDepth 4096 in
theorem run_stage [Finite G] (s : Grouping.Stage d t J) (reg : Regime A.card t J)
    (hC : markAllowance ≤ C) (hn : C ≤ A.card) (ha : NoUniqueSums A)
    (hp : 4 * (K A.card:ℝ) < Real.log (Nat.card G).minFac) :
    ∃ (T : Finset G) (hz : 0 ∈ T) (Q : Finset G)
        (τ : Trace A (s.alpha T hz) Q finalDegree 64),
      Nonempty (LaterMarks d τ C) ∧ (Q.card:ℝ) ≤ C*t*((K A.card:ℝ)/t)^2 := by
  let D := density (K A.card) t
  let H := topLevel A.card t
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr reg.tpos
  have hD : 2 ≤ D := by
    have hl : 128 ≤ (t:ℝ) := by exact_mod_cast reg.t_large
    have hK : (t:ℝ) ≤ K A.card := Nat.cast_le.mpr reg.length
    have hh : (K A.card:ℝ) ≤ D := reg.k_le_d
    linarith
  have hH : 1 ≤ H := (show 1 ≤ J+1 by omega).trans reg.j_lt
  have hfree := reg.free_names (A:=A) (O:=s.O) (a:=s.start) s.external s.counts
    (fun _ hy he => (s.outside _ (mem_sdiff.mpr ⟨hy,he⟩)).2)
  have hstart : ((s.O.image s.start.x).card:ℝ) ≤ 3*phaseBase A.card^97 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr s.exceptional
    push_cast at hx
    exact hx.trans (mul_le_mul_of_nonneg_left reg.phase_facts.2.2 (by norm_num))
  have hinit : Exceptional A s.O s.start s.F H := ⟨s.sub,s.ordinary,s.outside⟩
  obtain ⟨P,Q,b,e,p,k,u,z,hphase,hlevels,hsch,hcount,hround,hp',hq,hterm⟩ :=
    all_rounds hinit (K_pos reg.positive) (card_le_K_sq _) ha hp hfree
      reg.phase_facts.1 reg.phase_facts.2.1 hstart hH reg.k_le_d hD (by positivity)
      (by norm_num : (0:ℝ) ≤ 8081) s.external s.counts
  let T := signed (s.M ∪ P)
  have hzero : 0 ∈ T := mem_insert_self _ _
  let a := s.alpha T hzero
  have hmark : signed s.M ⊆ T := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hzero
    rcases mem_union.mp hx with hx|hx
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ hx))
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hx
    exact mem_insert_of_mem (mem_union_right _ (neg_mem_neg (mem_union_left _ hy)))
  have hP : P ⊆ a.P := by
    intro y hy
    have hy' : y ∈ T := mem_insert_of_mem (mem_union_left _ (mem_union_right _ hy))
    change y ∈ early d + T
    simpa using add_mem_add (early_zero d) hy'
  have he : 1 ≤ entryBound := by unfold entryBound; norm_num
  have hdeg : 6+8+2*beta entryBound ≤ finalDegree := Nat.le_add_right _ (directDegree 1 + 17)
  have hf : Frozen a (s.start.state A).stored 13 64 := s.frozen T hzero hmark
  let τ : Trace A a Q finalDegree 64 :=
    ⟨s.start,b,e,p,k,H,6,13,freeBound A.card + (6+2^50)*K A.card,D,entryBound,u,z,
      hf,by decide,by decide,hdeg,s.offsets T hzero,
      by linarith,he,hsch,hcount,hphase.mono hP,hlevels.mono hP,hterm⟩
  have hnT := combine_marks hC hn s.budget (hp'.trans (reg.elimination_marks hround))
  refine ⟨T,hzero,Q,τ,⟨⟨T,hzero,signed_neg _,rfl,hnT.1,hnT.2,?_⟩⟩,?_⟩
  · have hk (j : ℕ) : k j ≤ height :=
      (hsch j).level_rounds (mul_pos (zero_lt_one.trans_le reg.d_lower) (by positivity))
        he (hcount j)
    exact reg.copy_count hround hk (by unfold markAllowance at hC; linarith)
  · have hc := allowance_le hC
    have heq : C*(t:ℝ)*((K A.card:ℝ)/t)^2 = C*D := by
      unfold D density
      field_simp
    rw [heq]
    exact hq.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

end Green27
