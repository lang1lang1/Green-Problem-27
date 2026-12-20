import Green27.Lengths
import Green27.ExternalSource

/-! Deriving the frequency table estimates from the elimination trace. -/
open Finset Real
open scoped Pointwise
universe u
noncomputable section
namespace Green27
open Walk Preparation Elimination

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A : Finset G}
variable {t J b : ℕ} {C : ℝ}


theorem level_count {n : ℕ} (hn : 4 ≤ n) (ht : 0 < t) (hC : 4 ≤ C) :
    ((Ico J (topLevel n t)).card:ℝ)+1 ≤ C*log n := by
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by norm_num)
    rw [log_inv] at h
    linarith
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ log n := by
    have h := log_le_log (by norm_num) hn'
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at h
    push_cast at h
    linarith
  let j := (topLevel n t).pred
  have hj : j+1 = topLevel n t := rfl
  have hmax := (band_lengths n t j (by omega) ht (by omega)).2
  have he := log_le_log (by positivity) hmax
  rw [Nat.cast_pow,log_pow,Real.log_rpow (by linarith : (0:ℝ) < n)] at he
  push_cast at he
  have hs : ((Ico J (topLevel n t)).card:ℝ) ≤ (j:ℝ)+1 := by
    exact_mod_cast (show (Ico J (topLevel n t)).card ≤ j+1 by rw [Nat.card_Ico]; omega)
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

/-- Data required after the first grouping. The same trace must account
for the final representatives, the rows and the two lists of marks. -/
structure Completion (d : First A) (t J b : ℕ) (C : ℝ) where
  a : Alphabet G
  frequencies : a.F = original d t
  levels : a.s = Ico J (topLevel A.card t)
  Q : Finset G
  L : ℕ
  τ : Trace A a Q b L
  marks : LaterMarks d τ C
  pool : Finset d.p.S
  pool_ne : pool.Nonempty
  size : ℕ
  size_pos : 0 < size
  pool_le : pool.card ≤ 3*size
  mixed : ∀ j ∈ a.s, ∀ w ∈ a.B j, w ≠ 0 →
    ∃ (i y : d.p.S) (q : ℕ) (U V : Finset d.p.S) (f : d.p.S → d.p.S) (e : d.p.S → pool),
      (w = i.val - y.val ∨ -w = i.val - y.val) ∧
      Oriented d.I d.T i V f (fun l => (e l).val) ∧ (∀ l ∈ V, f l ∈ U) ∧
      (∀ l ∈ U, l.val - y.val ∈ higher a.s a.F j) ∧ 2^j ≤ q ∧
      U.card*q^3 ≤ 2*t ∧ Fintype.card d.p.S*q^3 ≤ 3*(t*size) ∧ size*2^j ≤ V.card*q^3
  extra : ℕ
  extra_le : ∀ j ∈ a.s, extra ≤ (2^j)^b*t
  reps : (Q.card:ℝ) ≤ C*t*((K A.card:ℝ)/t)^2
  source : ExternalSource A τ.errors a t J b (128*L) extra C

theorem Completion.to_table [Finite G] {d : First A} (e : Completion d t J b C)
    (hJ : 1 ≤ J) (hn : 0 < A.card) (hscale : AtScale A (K A.card) t) (hC : 1 ≤ C)
    (hm : ((e.a.s.card:ℝ)+1)*E e.τ.errors (errorLength e.a.s b t) ≤ t) :
    Nonempty (TableData d.p.S A (K A.card) t J b C) := by
  have hs (j : ℕ) (hj : j ∈ e.a.s) : j ∈ Ico J (topLevel A.card t) := e.levels ▸ hj
  have hl (j : ℕ) (hj : j ∈ e.a.s) := (mem_Ico.mp (hs j hj)).1
  obtain ⟨n,hc,h⟩ := e.τ.represent (fun j hj => hJ.trans (hl j hj))
  have hmix := e.mixed
  have ht : 0 < t := hscale.1
  have he := e.source.bound hC hscale hl
    (e.marks.row_errors (zero_mem_nsmul (errors_zero d.p.zero _))) e.marks.neg_errors hm
  rw [e.frequencies] at h hmix he
  have hm' : Fintype.card d.p.S ≤ 3*(K A.card)^2 := by
    rw [Fintype.card_coe]
    exact ((card_le_card d.p.sub).trans (card_le_K_sq _)).trans (by omega)
  refine ⟨⟨d.I,Subtype.val,d.T,e.τ.errors,e.marks.row_errors (zero_mem_nsmul (errors_zero d.p.zero _)),
    e.marks.neg_errors,⟨?_,d.table.preimages⟩,hm',fun i => d.p.sub i.property,e.a.s,hl,
    fun j hj => (band_lengths _ _ _ hn ht (mem_Ico.mp (hs j hj)).2).1,
    e.a.B,e.pool,e.pool_ne,e.size,e.size_pos,e.pool_le,hmix,e.Q,e.a.X,128*e.L,
    e.extra,n,hc,e.extra_le,e.reps,h,he,hm⟩⟩
  exact fun i hi j hj => e.marks.row_errors (d.table.equation i hi j hj)

/-- Uniformity of the construction in Sections 4–6. The exponent b
is fixed before the cutoff J. C may depend on J. -/
def HasTraces : Prop :=
  ∃ b J₀ : ℕ, ∀ J ≥ J₀, 10 ≤ J → ∃ N : ℕ, ∃ C : ℝ, 4 ≤ C ∧
    ∀ (Γ : Type u) [AddCommGroup Γ] [Finite Γ] [DecidableEq Γ],
      1 < Nat.card Γ → Odd (Nat.card Γ) →
      ∀ (A : Finset Γ), 0 ∈ A → NoUniqueSums A → N ≤ A.card →
        4 * (K A.card : ℝ) < log (Nat.card Γ).minFac →
        ∀ t : ℕ, AtScale A (K A.card) t →
          (K A.card : ℝ) < E A t * √((K A.card : ℝ)/t) →
          (K A.card : ℝ)/t ≤ (log A.card)^2 →
          ∀ d : First A, PrimaryStage d J t → Nonempty (Completion d t J b C)

theorem tables_of_traces (h : HasTraces.{u}) : HasTables.{u} := by
  obtain ⟨b,J₀,h⟩ := h
  refine ⟨b,?_⟩
  intro j hj
  let J := max j J₀
  have hJ : 10 ≤ J := hj.trans (le_max_left _ _)
  obtain ⟨N,C,hC,finish⟩ := h J (le_max_right _ _) hJ
  have hC' : 1 ≤ C := by linarith
  have hM : 4 ≤ markConstant C b := by
    unfold markConstant
    linarith [Nat.cast_nonneg (α:=ℝ) (markExponent C b)]
  obtain ⟨N',hN'⟩ := marks_at_scale.{u} (show 0 < markConstant C b by linarith)
  refine ⟨max (max N N') 4,C,hC',?_⟩
  intro Γ _ _ _ hn ho A ha hu hN hp t hs ht hlog
  obtain ⟨hNN,h4⟩ := max_le_iff.mp hN
  have hn' : 0 < A.card := card_pos.mpr ⟨0,ha⟩
  have hd : 0 < degreeCut A.card := Nat.ceil_pos.mpr (by positivity)
  have hr : 0 < roundCut A.card := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨d⟩ := prepare ha hu hd hr hp
  obtain ⟨e⟩ := finish Γ hn ho A ha hu ((le_max_left _ _).trans hNN) hp t hs ht hlog d
    (first_groups d hn' hs J)
  have ht' : 0 < t := hs.1
  have count : (e.a.s.card:ℝ)+1 ≤ markConstant C b*log A.card := by
    rw [e.levels]
    exact level_count h4 ht' hM
  have coeff := e.marks.estimate hC h4 hs.2.1 (fun j hj => by
    rw [e.levels] at hj
    exact (band_lengths _ _ _ hn' ht' (mem_Ico.mp hj).2).1)
  have hm := hN' _ ((le_max_right _ _).trans hNN) _ _ _ _ hs.1 hlog count coeff
  obtain ⟨p⟩ := e.to_table (by omega) hn' hs hC' hm
  have hlarge (i : ℕ) (hi : i ∈ p.s) : j ≤ i := (le_max_left j J₀).trans (p.large i hi)
  exact ⟨d.p.S,⟨_,(d.p.f 0).property⟩,⟨{p with large := hlarge}⟩⟩

theorem group_order_of_traces (h : HasTraces.{u}) : GroupOrder.{u} :=
  group_order_of_tables (tables_of_traces h)

theorem prime_order_of_traces (h : HasTraces.{0}) : PrimeOrder :=
  prime_order_of_group_order (group_order_of_traces h)

end Green27
