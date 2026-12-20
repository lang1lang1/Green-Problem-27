import Green27.GroupingRange

/-! The dyadic threshold and numerical bounds for the size split (Section 5.2). -/

open Real Finset

namespace Green27.Grouping
open Green27.Walk

variable {K m t lo l r M W : ℕ} {D : ℝ}

/-- The least admissible frequency threshold for the large remainder. -/
lemma choose_level (hr : 0 < r) (hk : t ≤ K)
    (hb : m*t^2 ≤ r*(2^lo)^2*K^2) :
    ∃ l ≥ lo, 10*m ≤ 2^l*r ∧ 2^l*t^2 ≤ 20*(2^lo)^2*K^2 := by
  let p (l : ℕ) := lo ≤ l ∧ 10*m ≤ 2^l*r
  have hex : ∃ l, p l := by
    refine ⟨lo+10*m,Nat.le_add_right _ _,?_⟩
    exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self.le.trans
      (Nat.le_mul_of_pos_right _ hr))
  have hp := Nat.find_spec hex
  let l := Nat.find hex
  refine ⟨l,hp.1,hp.2,?_⟩
  by_cases h : l = lo
  · rw [h]
    have hW : 0 < 2^lo := by positivity
    exact Nat.mul_le_mul (by rw [pow_two]; nlinarith) (Nat.pow_le_pow_left hk _)
  have hl : lo < l := lt_of_le_of_ne hp.1 (Ne.symm h)
  have hprev : 2^(l-1)*r < 10*m := by
    by_contra! hn
    exact Nat.find_min hex (show l-1 < l by omega) ⟨by omega,hn⟩
  apply le_of_mul_le_mul_right _ hr
  calc
    _ = 2 * (2^(l-1)*r) * t^2 := by
      rw [show 2^l = 2^(l-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring
    _ ≤ 2 * (10*m)*t^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprev.le)
    _ = 20 * (m*t^2) := by ring
    _ ≤ 20 * (r*(2^lo)^2*K^2) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

lemma large_estimates (ht : 0 < t) (hr : 0 < r) (hM : M ≤ 3*m)
    (hm : m ≤ K^2) (he : D*t = (K:ℝ)^2) (hb : m*t^2 ≤ r*W^2*K^2)
    (hl : 2^l*t^2 ≤ 20*W^2*K^2) :
    let h := (K:ℝ)/t
    (M:ℝ)/r ≤ 3*W^2*h^2 ∧ (M:ℝ)/√r ≤ 3*W*K*h ∧
      (M:ℝ) * (((2^l:ℕ):ℝ)*D) / r ≤ 60*W^4*K*h^5 := by
  intro h
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hm' : (m:ℝ) ≤ r*W^2*h^2 := by
    unfold h
    rw [div_pow, ← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast hb
  have hM' : (M:ℝ) ≤ 3*m := by exact_mod_cast hM
  have hk : (m:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast hm
  have hh : 0 ≤ h := by unfold h; positivity
  have h₁ : (M:ℝ)/r ≤ 3*W^2*h^2 := by
    rw [div_le_iff₀ hr']
    exact hM'.trans ((mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 3)).trans_eq
      (by ring))
  refine ⟨h₁,?_,?_⟩
  · rw [div_le_iff₀ (sqrt_pos.mpr hr')]
    refine hM'.trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    calc
      (3*(m:ℝ))^2 = 9*((m:ℝ)*m) := by ring
      _ ≤ 9*((r*W^2*h^2)*K^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul hm' hk (by positivity) (by positivity)) (by norm_num)
      _ = _ := by rw [mul_pow,Real.sq_sqrt hr'.le]; ring
  · have hL : (((2^l:ℕ):ℝ)) ≤ 20*W^2*h^2 := by
      unfold h
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact_mod_cast hl
    have hd : D = K*h := by
      unfold h
      rw [← mul_div_assoc,eq_div_iff ht'.ne',← sq]
      exact he
    rw [hd,mul_div_right_comm]
    exact (mul_le_mul h₁ (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (K:ℝ)*h))
      (by positivity) (by positivity)).trans_eq (by ring)

lemma middle_fraction (ht : 0 < t) (hk : t ≤ K) (hw : 2 ≤ W)
    (hb : r*W^2*K^2 ≤ m*t^2) : 4*r ≤ m := by
  apply le_of_mul_le_mul_right _ (pow_pos ht 2)
  rw [mul_comm 4]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left r (Nat.pow_le_pow_left hw 2))
    (Nat.pow_le_pow_left hk 2)).trans hb

variable {L : Type*} [Fintype L] [DecidableEq L] {I R : Finset L} {table : Table L}

structure DenseRows (I R : Finset L) (table : Table L) (K t W : ℕ) (Δ : ℝ) : Prop where
  rows : ∀ i ∈ R, ∃ J ⊆ R, 9*R.card ≤ 10*J.card ∧ Usable I table Δ i J
  ratio : (Fintype.card L:ℝ)/R.card ≤ 3*W^2*((K:ℝ)/t)^2
  root : (Fintype.card L:ℝ)/√R.card ≤ 3*W*K*((K:ℝ)/t)
  degree : (Fintype.card L:ℝ)*Δ/R.card ≤ 60*W^4*K*((K:ℝ)/t)^5

theorem Residue.large (h : Residue I R table K t lo)
    (ht : 0 < t) (hk : t ≤ K) (hr : 20 ≤ R.card)
    (hM : Fintype.card L ≤ 3*I.card) (hm : I.card ≤ K^2)
    (he : D*t = (K:ℝ)^2) (hb : I.card*t^2 ≤ R.card*(2^lo)^2*K^2) :
    ∃ l ≥ lo, DenseRows I R table K t (2^lo) (((2^l:ℕ):ℝ)*D) := by
  have hr' : 0 < R.card := by omega
  obtain ⟨l,hl,h₁,h₂⟩ := choose_level hr' hk hb
  obtain ⟨a,b,c⟩ := large_estimates ht hr' hM hm he hb h₂
  exact ⟨l,hl,h.dense ht he hr hl h₁,a,b,c⟩

variable {P : Type*} [Nonempty P] {B : P → Finset L}

/-- The three alternatives for the remainder after the primary grouping. -/
theorem Residue.cases [Nonempty ↥(univ \ (I \ R))]
    (h : Residue I R table K t lo) (ht : 0 < t) (hk : t ≤ K) (hl : 2 ≤ lo)
    (hM : Fintype.card L ≤ 3*I.card) (hm : I.card ≤ K^2)
    (he : D*t = (K:ℝ)^2) (indexing : ∀ a ∈ I \ R, ∃ b : P, a ∈ B b)
    (U : ℕ) (hu : 20 ≤ U) (hx : Fintype.card L ≤ I.card + 2*U) :
    let W : ℕ := 2^lo
    let k := ⌈(t:ℝ)/W⌉₊
    R.card ≤ U ∨ (∃ l ≥ lo, DenseRows I R table K t W (((2^l:ℕ):ℝ)*D)) ∨
    ((univ \ (I \ R)).card ≤ 3*R.card ∧ R.card ≤ k^2 ∧
    W*(R.card:ℝ)*D ≤ k*(I.card:ℝ) ∧
    ∃ T₀ T₁ T₂ : Finset L, R = T₀ ∪ T₁ ∪ T₂ ∧ Disjoint T₀ T₁ ∧
      Disjoint T₀ T₂ ∧ Disjoint T₁ T₂ ∧
      (∀ i ∈ T₀, Both I (I \ R) table (W*D) i) ∧
      Nonempty (MixedPartners I T₁ (univ \ (I \ R)) table W D B) ∧
      (∀ i ∈ T₂, Neither I (I \ R) table (W*D) i)) := by
  intro W k
  by_cases hs : R.card ≤ U
  · exact Or.inl hs
  by_cases hb : I.card*t^2 ≤ R.card*W^2*K^2
  · exact Or.inr (Or.inl (h.large ht hk (by omega) hM hm he hb))
  have hw : 2 ≤ W := by
    exact le_trans (by decide : 2 ≤ 2^2) (Nat.pow_le_pow_right (by decide) hl)
  have hmid := le_of_not_ge hb
  obtain ⟨a,b⟩ := middle_sizes (ht.trans_le hk) ht hw hm hmid
  rw [← (eq_div_iff (by exact_mod_cast ht.ne' : (t:ℝ) ≠ 0)).mpr he] at b
  exact Or.inr (Or.inr ⟨h.enlarged (by omega),a,b,
    h.trichotomy ht he hl (middle_fraction ht hk hw hmid) indexing⟩)

end Green27.Grouping
