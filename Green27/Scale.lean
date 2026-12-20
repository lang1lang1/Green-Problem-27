import Green27.Extremal

/-! The length maximizing the normalized logarithmic size of an iterated sumset. -/
open Finset Real
open scoped Pointwise

universe u
namespace Green27
noncomputable section

def K (n : ℕ) : ℕ := ⌈√(n:ℝ)⌉₊

lemma K_pos {n : ℕ} (hn : 0 < n) : 0 < K n :=
  Nat.ceil_pos.mpr (by positivity)

lemma K_le {n : ℕ} (hn : 0 < n) : (K n : ℝ) ≤ 2 * √(n:ℝ) := by
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (n:ℝ))
  have h : 1 ≤ √(n:ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using
      (show (1:ℝ) ≤ n by exact_mod_cast hn))
  unfold K
  linarith

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def E (A : Finset G) (s : ℕ) : ℝ := log (s • A).card

def AtScale (A : Finset G) (k t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ k ∧ ∀ s : ℕ, 1 ≤ s → s ≤ k → E A s ≤ E A t * √((s:ℝ)/t)

theorem scale_exists (A : Finset G) {k : ℕ} (hk : 0 < k) : ∃ t, AtScale A k t := by
  have hne : (Icc 1 k).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,hk⟩⟩
  obtain ⟨t,ht,hm⟩ := (Icc 1 k).exists_max_image (fun i => E A i / √(i:ℝ)) hne
  obtain ⟨htk, htk'⟩ := mem_Icc.mp ht
  refine ⟨t,htk,htk',?_⟩
  intro s hs hsk
  have h := hm s (mem_Icc.mpr ⟨hs,hsk⟩)
  have hsp : (0:ℝ) < s := by exact_mod_cast (show 0 < s from hs)
  have htp : (0:ℝ) < t := by exact_mod_cast (show 0 < t from htk)
  rw [sqrt_div hsp.le]
  exact ((div_le_iff₀ (sqrt_pos_of_pos hsp)).mp h).trans (by apply le_of_eq; ring)

theorem E_le (A : Finset G) (hn : A.Nonempty) (t : ℕ) :
    E A t ≤ (t:ℝ) * log A.card := by
  have hc : 0 < ((t • A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn.nsmul)
  unfold E
  rw [← log_pow]
  exact Real.log_le_log hc (by exact_mod_cast card_nsmul_le (s := A) (n := t))

theorem ratio_le {A : Finset G} {k t : ℕ} (hn : A.Nonempty)
    (hs : AtScale A k t) (hbig : (k:ℝ) < E A t * √((k:ℝ)/t)) :
    (k:ℝ)/t ≤ (log A.card)^2 := by
  have ht : (0:ℝ) < t := by exact_mod_cast (show 0 < t from hs.1)
  have hk : (0:ℝ) < k := ht.trans_le (by exact_mod_cast hs.2.1)
  have hp := div_pos hk ht
  have hh : (k:ℝ) < (t:ℝ) * log A.card * √((k:ℝ)/t) :=
    hbig.trans_le (mul_le_mul_of_nonneg_right (E_le A hn t) (sqrt_nonneg _))
  have hsq := sq_sqrt hp.le
  have h1 : (k:ℝ)/t < log A.card * √((k:ℝ)/t) :=
    (div_lt_iff₀ ht).mpr (by linarith)
  have h2 : √((k:ℝ)/t) < log A.card := by
    apply lt_of_mul_lt_mul_right _ (sqrt_nonneg ((k:ℝ)/t))
    nlinarith only [hsq,h1]
  exact hsq.ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) h2.le _)

private lemma maximize_to_target {A : Finset G} {k t : ℕ} {C : ℝ}
    (hs : AtScale A k t) (hc : 0 ≤ C)
    (he : E A t ≤ C * t * (1 + log ((k:ℝ)/t))) :
    E A k ≤ 2 * C * k := by
  have ht : (0:ℝ) < t := by exact_mod_cast (show 0 < t from hs.1)
  have hk : (0:ℝ) < k := ht.trans_le (by exact_mod_cast hs.2.1)
  have hp := div_pos hk ht
  have hlog : 1 + log ((k:ℝ)/t) ≤ 2 * √((k:ℝ)/t) := by
    have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hp)
    rw [Real.log_sqrt hp.le] at hh
    linarith
  have htgt := hs.2.2 k (hs.1.trans hs.2.1) le_rfl
  refine htgt.trans (mul_le_mul_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_left hlog (by positivity))) (sqrt_nonneg _) |>.trans ?_)
  rw [mul_assoc _ (2 * _), mul_assoc 2, mul_self_sqrt hp.le]
  apply le_of_eq
  field_simp

/-- Real estimates only enter the large-scale regime in Sections 3–7. -/
def ScaleEstimate (G : Type*) [AddCommGroup G] [DecidableEq G] (N : ℕ) (C : ℝ) : Prop :=
  ∀ (A : Finset G), 0 ∈ A → NoUniqueSums A → N ≤ A.card →
    4 * (K A.card : ℝ) < log (Nat.card G).minFac →
    ∀ t : ℕ, AtScale A (K A.card) t →
      (K A.card : ℝ) < E A t * √((K A.card : ℝ)/t) →
      (K A.card : ℝ)/t ≤ (log A.card)^2 →
      E A t ≤ C * t * (1 + log ((K A.card : ℝ)/t))

private lemma scaled_growth {N : ℕ} {C : ℝ} (hc : 1 ≤ C) (he : ScaleEstimate G N C)
    {A : Finset G} (ha : 0 ∈ A) (hu : NoUniqueSums A) (hn : N ≤ A.card)
    (hp : 4 * (K A.card : ℝ) < log (Nat.card G).minFac) :
    E A (K A.card) ≤ 2 * C * K A.card := by
  have hne : A.Nonempty := ⟨0,ha⟩
  obtain ⟨t,hs⟩ := scale_exists A (K_pos (card_pos.mpr hne))
  rcases lt_or_ge (K A.card : ℝ) (E A t * √((K A.card : ℝ)/t)) with h | h
  · exact maximize_to_target hs (by linarith) (he A ha hu hn hp t hs h (ratio_le hne hs h))
  · exact (hs.2.2 _ (hs.1.trans hs.2.1) le_rfl).trans
      (h.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) (K A.card)]))

variable [Finite G]

def sizeConstant (N : ℕ) (C : ℝ) : ℝ :=
  let L := ⌈exp (2*C)⌉₊
  8 + 2 * ((L:ℝ)+1) * log L + N * log 2

theorem sizeConstant_pos (N : ℕ) (C : ℝ) : 0 < sizeConstant N C := by
  have h := log_natCast_nonneg ⌈exp (2*C)⌉₊
  have h' : 0 ≤ log 2 := log_nonneg (by norm_num)
  unfold sizeConstant
  dsimp only
  positivity

/-- Unconditional reduction, including small cardinalities and the case in
which the target sumset is already small. -/
theorem group_log_of_scale {N : ℕ} {C : ℝ} (hc : 1 ≤ C) (he : ScaleEstimate G N C)
    (A : Finset G) (hne : A.Nonempty) (hu : NoUniqueSums A) :
    log (Nat.card G).minFac ≤ sizeConstant N C * √(A.card:ℝ) := by
  let L := ⌈exp (2*C)⌉₊
  have hn := card_pos.mpr hne
  have h1 : 1 ≤ √(A.card:ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using
      (show (1:ℝ) ≤ A.card by exact_mod_cast hn))
  have hp : 0 < ((Nat.card G).minFac : ℝ) :=
    Nat.cast_pos.mpr (Nat.minFac_pos _)
  have hl := log_natCast_nonneg L
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hc8 : 8 ≤ sizeConstant N C := by
    change 8 ≤ 8 + 2 * ((L:ℝ)+1) * log L + N * log 2
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  by_cases hnN : N ≤ A.card
  case neg =>
    have hbound := minFac_le_two_pow hne hu
    have hlog := log_le_log hp (show ((Nat.card G).minFac:ℝ) ≤ (2:ℝ) ^ A.card by
      exact_mod_cast hbound)
    rw [log_pow] at hlog
    have hh : (A.card:ℝ) ≤ N := by exact_mod_cast (show A.card ≤ N by omega)
    refine hlog.trans ((mul_le_mul_of_nonneg_right hh h2).trans ?_)
    apply le_trans _ (le_mul_of_one_le_right (sizeConstant_pos N C).le h1)
    change (N:ℝ) * log 2 ≤ 8 + 2 * ((L:ℝ)+1) * log L + N * log 2
    exact le_add_of_nonneg_left (by positivity)
  by_cases hlarge : 4 * (K A.card:ℝ) < log (Nat.card G).minFac
  case neg =>
    exact le_trans (le_of_not_gt hlarge) (by nlinarith [K_le hn])
  have hg : ∀ B : Finset G, B.card = A.card → 0 ∈ B → NoUniqueSums B →
      (K A.card • B).card ≤ L ^ K A.card := by
    intro B hb h0 hB
    rw [← hb]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_pow]
    have hpB : 0 < ((K B.card • B).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,h0⟩))
    have hB' := scaled_growth hc he h0 hB (hb ▸ hnN) (by rwa [hb])
    have hB'' := (Real.log_le_iff_le_exp hpB).mp hB'
    rw [mul_comm (2*C), Real.exp_nat_mul] at hB''
    exact hB''.trans (pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _)
  have hz := minFac_of_growth hne hu (K_pos hn) hg
  have hy := log_le_log hp (show ((Nat.card G).minFac:ℝ) ≤
    ((L:ℝ) ^ K A.card) ^ (L+1) by exact_mod_cast hz)
  rw [log_pow,log_pow,Nat.cast_add,Nat.cast_one] at hy
  have hcn : 2 * ((L:ℝ)+1) * log L ≤ sizeConstant N C := by
    change _ ≤ 8 + 2 * ((L:ℝ)+1) * log L + N * log 2
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by norm_num)) (by positivity)
  calc
    _ ≤ _ := hy
    _ ≤ ((L:ℝ)+1) * ((2 * √(A.card:ℝ)) * log L) := by
      gcongr
      exact K_le hn
    _ = (2 * ((L:ℝ)+1) * log L) * √(A.card:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcn (sqrt_nonneg _)

/-- The implication from the maximizing-length estimate to the two-sided
order in Theorem 1.1, uniform in all finite abelian groups of odd order. -/
theorem order_of_scale_estimate {N : ℕ} {C : ℝ} (hc : 1 ≤ C)
    (he : ∀ (G : Type u) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → Odd (Nat.card G) → ScaleEstimate G N C) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (G : Type u) [AddCommGroup G] [Finite G],
        1 < Nat.card G → Odd (Nat.card G) →
        c₁ * (log (Nat.card G).minFac)^2 ≤ minimum G ∧
        (minimum G : ℝ) ≤ c₂ * (log (Nat.card G).minFac)^2 := by
  classical
  obtain ⟨U,hU,up⟩ := group_upper
  have hpos := sizeConstant_pos N C
  refine ⟨(sizeConstant N C ^ 2)⁻¹,U,by positivity,hU,?_⟩
  intro Γ _ _ hn ho
  refine ⟨?_,up Γ hn ho⟩
  obtain ⟨A,ha,hm,h⟩ := group_spec Γ hn ho
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hg := group_log_of_scale hc (he Γ hn ho) A hA h
  have hsq := pow_le_pow_left₀ (log_natCast_nonneg _) hg 2
  rw [mul_pow, Real.sq_sqrt (by positivity),ha] at hsq
  exact (inv_mul_le_iff₀ (by positivity)).mpr hsq

end
end Green27
