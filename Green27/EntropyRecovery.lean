import Green27.EntropyPathCount

/-! Sequential recovery along the partner path. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy

variable {Ω α β V γ : Type*} [Fintype Ω] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype V] [DecidableEq V] [DecidableEq γ] {n : ℕ}

def possibilities (X : Ω → α) (Y : Ω → β) (x : α) :=
  (univ.filter fun ω => X ω = x).image Y

omit [Fintype β] in
lemma possibility (X : Ω → α) (Y : Ω → β) (ω : Ω) :
    Y ω ∈ possibilities X Y (X ω) :=
  mem_image.mpr ⟨ω, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

/-- Mean cardinality of a conditional support bounds conditional entropy. -/
theorem cond_card (P : Walk.Law Ω) (X : Ω → α) (Y : Ω → β)
    {K : ℝ} (hk : 0 < K)
    (hm : ∑ ω, P.p ω * ((possibilities X Y (X ω)).card : ℝ) ≤ K) :
    cond P Y X ≤ Real.log K := by
  let S := possibilities X Y
  let q (x : α) (y : β) := if y ∈ S x then ((S x).card : ℝ)⁻¹ else 0
  have hp (ω : Ω) : 0 < ((S (X ω)).card : ℝ) := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_, possibility X Y ω⟩)
  have hq (x : α) (y : β) : 0 ≤ q x y := by unfold q; split <;> positivity
  have hy (ω : Ω) : q (X ω) (Y ω) = ((S (X ω)).card : ℝ)⁻¹ :=
    ite_eq_left (possibility X Y ω)
  have ht : ∀ x ∈ outcomes X, ∑ y, q x y ≤ 1 := by
    intro x hx
    obtain ⟨ω,-,rfl⟩ := mem_image.mp hx
    unfold q
    rw [← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      mul_inv_cancel₀ (hp ω).ne']
  have h := conditional_reference P X Y q hq
    (fun ω => (hy ω).symm ▸ inv_pos.mpr (hp ω)) ht
  simp_rw [hy, Real.log_inv,mul_neg,sum_neg_distrib,neg_neg] at h
  have he := log_weights P (fun ω (_ : Unit) => ((S (X ω)).card : ℝ))
    (fun ω _ => hp ω) hk (by simpa using hm)
  exact h.trans (by simpa using he)

def history (Y : Ω → α) (v : Ω → V) (b : Fin n → Ω → β) (m : ℕ) (ω : Ω) :=
  (Y ω,v ω,fun i => if i.val < m then some (b i ω) else none)

omit [Fintype Ω] [Fintype V] [Fintype β] [DecidableEq α] [DecidableEq V] [DecidableEq β] in
lemma history_iff (Y : Ω → α) (v : Ω → V) (b : Fin n → Ω → β) (m : ℕ) (ω ω' : Ω) :
    history Y v b m ω = history Y v b m ω' ↔
    Y ω = Y ω' ∧ v ω = v ω' ∧ ∀ i : Fin n, i.val < m → b i ω = b i ω' := by
  simp only [history, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨e,h,hb⟩
    exact ⟨e,h,fun i hi => by simpa [hi] using hb i⟩
  · rintro ⟨e,h,hb⟩
    refine ⟨e,h,?_⟩
    intro i
    split
    · exact congrArg some (hb i (by assumption))
    · rfl

/-- Start with a vertex, then identify each edge using its mean
number of possibilities given the two lists and the previous edges. -/
theorem chain_recovery (P : Walk.Law Ω) (Y : Ω → α) (v : Ω → V)
    (b : Fin n → Ω → β) (Z : Ω → γ)
    {K : ℝ} (hk : 0 < K)
    (hi : ∀ i : Fin n,
      ∑ ω, P.p ω * ((possibilities (history Y v b i.val) (b i)
        (history Y v b i.val ω)).card : ℝ) ≤ K)
    (hZ : ∀ ω ω', (∀ i, b i ω = b i ω') → Z ω = Z ω') :
    H P Z ≤ H P Y + Real.log (Fintype.card V) + n * Real.log K := by
  have h (m : ℕ) (hm : m ≤ n) :
      H P (history Y v b m) ≤ H P Y + Real.log (Fintype.card V) + m * Real.log K := by
    induction m with
    | zero =>
      have e : H P (history Y v b 0) ≤ H P (pair Y v) := by
        apply entropy_mono
        intro ω ω' he
        rw [history_iff]
        exact ⟨(Prod.mk.inj he).1, (Prod.mk.inj he).2, fun _ h => by omega⟩
      have hv := (entropy_le_log_card P v).trans (Real.log_le_log
        (Nat.cast_pos.mpr (outcome_card_pos P v)) (Nat.cast_le.mpr (card_le_univ _)))
      simpa using e.trans ((entropy_pair_le P Y v).trans (add_le_add le_rfl hv))
    | succ m ih =>
      let i : Fin n := ⟨m,hm⟩
      have e : H P (history Y v b (m+1)) ≤ H P (pair (history Y v b m) (b i)) := by
        apply entropy_mono
        intro ω ω' he
        obtain ⟨hh,hi⟩ := Prod.mk.inj he
        obtain ⟨ey,ev,hb⟩ := (history_iff _ _ _ _ _ _).mp hh
        rw [history_iff]
        refine ⟨ey,ev,fun j hj => ?_⟩
        by_cases hji : j = i
        · exact hji.symm ▸ hi
        · have hn : j.val ≠ m := fun eq => hji (Fin.ext eq)
          exact hb j (by omega)
      have hcond := cond_card P (history Y v b m) (b i) hk (hi i)
      unfold cond at hcond
      push_cast
      linarith only [hcond, e, ih (by omega)]
  apply le_trans _ (h n le_rfl)
  apply entropy_mono
  intro ω ω' eh
  exact hZ ω ω' fun i => ((history_iff _ _ _ _ _ _).mp eh).2.2 i i.isLt

end Green27.Entropy
