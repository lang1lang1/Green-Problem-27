import Green27.CanonicalCounts
import Green27.Ternary
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Two progressions for all bases

Let qᵢ = ⌊p/bⁱ⌋. Put Rᵢ = qᵢ − bqᵢ₊ₖ and Yᵢ = −qᵢ. This gives exact
length-k transitions even in base two. At the start, bR₀ differs from Yₖ₋₂
modulo p by the integer encoded by two digits. All other rounding errors
also fit in the same interval.
-/

namespace Green27
open scoped Pointwise

namespace Progressions

variable {b p N k : ℕ}

def q (b p i : ℕ) : ℤ := (p / b ^ i : ℕ)
def R (b p k i : ℕ) : ℤ := q b p i - b * q b p (i+k)
def Y (b p i : ℕ) : ℤ := -q b p i

private lemma digit (hb : 2 ≤ b) (p i : ℕ) :
    0 ≤ q b p i - b * q b p (i+1) ∧ q b p i - b * q b p (i+1) < b := by
  simp only [q, pow_succ, ← Nat.div_div_eq_div_mul]
  let n := p / b^i
  have he : (b:ℤ) * (n / b : ℕ) + (n % b : ℕ) = (n:ℤ) := by
    exact_mod_cast Nat.div_add_mod n b
  have hm : n % b < b := Nat.mod_lt n (by omega)
  change 0 ≤ (n:ℤ) - b * (n/b : ℕ) ∧ (n:ℤ) - b * (n/b : ℕ) < b
  omega

private lemma consecutive (hb : 2 ≤ b) (p k i : ℕ) :
    -(b:ℤ)^2 < b * R b p k (i+1) - R b p k i ∧
    b * R b p k (i+1) - R b p k i < (b:ℤ)^2 := by
  obtain ⟨hl,hu⟩ := digit hb p i
  obtain ⟨hl',hu'⟩ := digit hb p (i+k)
  unfold R
  rw [show i+1+k = i+k+1 by omega]
  have hb' : (2:ℤ) ≤ b := by exact_mod_cast hb
  constructor
  · nlinarith [mul_nonneg (by omega : 0 ≤ (b:ℤ)) hl']
  · nlinarith [mul_lt_mul_of_pos_left hu' (by omega : 0 < (b:ℤ))]

private lemma start (hb : 2 ≤ b) (hk : 2 ≤ k) (p : ℕ) :
    0 ≤ q b p (k-2) - (b:ℤ)^2 * q b p k ∧
    q b p (k-2) - (b:ℤ)^2 * q b p k < (b:ℤ)^2 := by
  obtain ⟨hl,hu⟩ := digit hb p (k-2)
  obtain ⟨hl',hu'⟩ := digit hb p (k-1)
  rw [show k-2+1 = k-1 by omega] at hl hu
  rw [show k-1+1 = k by omega] at hl' hu'
  have hb' : (2:ℤ) ≤ b := by exact_mod_cast hb
  have hu'' : q b p (k-1) - b * q b p k ≤ (b:ℤ)-1 := by omega
  constructor
  · nlinarith [mul_nonneg (by omega : 0 ≤ (b:ℤ)) hl']
  · nlinarith [mul_le_mul_of_nonneg_left hu'' (by omega : 0 ≤ (b:ℤ))]

private lemma end_bounds (hn : Nat.log b p = N + 3) (hp : 0 < p) (hb : 2 ≤ b) (hk : 2 ≤ k) :
    (-(b:ℤ)^4 < Y b p N ∧ Y b p N ≤ -(b:ℤ)^2) ∧
    (b:ℤ)^2 ≤ R b p k N ∧ R b p k N < (b:ℤ)^4 := by
  have hlow : b^3 ≤ p / b ^ N := by
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
    have h := Nat.pow_log_le_self b hp.ne'
    rw [hn, pow_add] at h
    exact h
  have hhi : p / b ^ N < b^4 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
    have h := Nat.lt_pow_succ_log_self (show 1 < b by omega) p
    rw [hn, show (N+3).succ = N + 4 by omega, pow_add] at h
    exact h
  have h2 : 2*b^2 ≤ p / b^N := by
    refine le_trans ?_ hlow
    exact (Nat.mul_le_mul_right (b^2) hb).trans (by rw [← pow_succ'])
  have hq : 2*(b:ℤ)^2 ≤ q b p N := by unfold q; exact_mod_cast h2
  have hq' : q b p N < (b:ℤ)^4 := by unfold q; exact_mod_cast hhi
  have hmono : q b p (N+k) ≤ q b p (N+2) := by
    unfold q
    norm_cast
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by omega : 0 < b) (by omega)) (by positivity)
  have hd := (digit hb p N).1
  have hd' := (digit hb p (N+1)).1
  have hmul : (b:ℤ)*q b p (N+k) ≤ q b p (N+1) := by
    nlinarith [mul_le_mul_of_nonneg_left hmono (by positivity : (0:ℤ) ≤ b)]
  have hp1 : 0 ≤ q b p (N+1) := by unfold q; positivity
  have hhalf : 2*q b p (N+1) ≤ q b p N := by
    have hb' : (2:ℤ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hpos : 0 ≤ (b:ℤ) * q b p (N+k) := by unfold q; positivity
  unfold Y R
  have := sq_nonneg (b:ℤ)
  omega

def seed (b p N k : ℕ) : Finset (ZMod p) :=
  ((Finset.range (N+1)).image fun i => (R b p k i : ZMod p)) ∪
  ((Finset.range k).image fun j => (Y b p j : ZMod p)) ∪
  ((Finset.range (N/k+1)).image fun j => (Y b p (N%k + j*k) : ZMod p)) ∪
  ((Finset.Icc (Y b p N) (R b p k N)).image fun z : ℤ => (z : ZMod p))

private lemma mem_R {i : ℕ} (hi : i ≤ N) : (R b p k i : ZMod p) ∈ seed b p N k :=
  Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

private lemma mem_Y {j : ℕ} (hj : j < k) : (Y b p j : ZMod p) ∈ seed b p N k :=
  Finset.mem_union_left _ <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

private lemma mem_Y_jump {a : ℕ} (ha : a ≤ N / k) :
    (Y b p (N%k + a*k) : ZMod p) ∈ seed b p N k :=
  Finset.mem_union_left _ <| Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩

private lemma mem_interval {z : ℤ} (hlo : Y b p N ≤ z) (hhi : z ≤ R b p k N) :
    (z : ZMod p) ∈ seed b p N k :=
  Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hlo,hhi⟩, rfl⟩

private lemma seed_card_le (hn : Nat.log b p = N + 3) (hp : 0 < p) (hb : 2 ≤ b) (hk : 2 ≤ k) :
    (seed b p N k).card ≤ N + k + N / k + (2*b^4+2) := by
  have h := end_bounds hn hp hb hk
  have interval : (Finset.Icc (Y b p N) (R b p k N)).card ≤ 2*b^4 := by
    rw [Int.card_Icc]
    have he : ((b^4 : ℕ):ℤ) = (b:ℤ)^4 := by push_cast; rfl
    omega
  unfold seed
  apply (Finset.card_union_le _ _).trans
  apply le_trans (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
    interval)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Finset.card_image_le
    Finset.card_image_le) le_rfl) le_rfl)
  simp only [Finset.card_range]
  omega

private def Witness (b : ℕ) (C : Finset (ZMod p)) (x : ZMod p) : Prop :=
  ∃ s, Replacement b C x s

private lemma witness_of_three {C : Finset (ZMod p)} (hb : 2 ≤ b)
    {x u v w : ZMod p} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    (hne : u ≠ x) (he : u + v + (b-2) • w = b • x) : Witness b C x := by
  refine ⟨u ::ₘ v ::ₘ Multiset.replicate (b-2) w, ?_, ?_, ?_, u, by simp, hne⟩
  · rw [Multiset.card_cons,Multiset.card_cons,Multiset.card_replicate]
    omega
  · rw [Multiset.sum_cons,Multiset.sum_cons,Multiset.sum_replicate,← add_assoc]
    exact he
  · intro y hy
    rcases Multiset.mem_cons.mp hy with rfl|hy
    · exact hu
    rcases Multiset.mem_cons.mp hy with rfl|hy
    · exact hv
    exact (Multiset.mem_replicate.mp hy).2.symm ▸ hw

private lemma interior (hb : 2 ≤ b) (hp : 1 < p) (z : ℤ)
    (hl : Y b p N < z) (hr : z < R b p k N) : Witness b (seed b p N k) (z : ZMod p) := by
  have : Fact (1 < p) := ⟨hp⟩
  refine witness_of_three hb
    (mem_interval (z := z+1) (by omega) (by omega))
    (mem_interval (z := z-1) (by omega) (by omega))
    (mem_interval hl.le hr.le) ?_ ?_
  · push_cast
    exact fun h => one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
  · push_cast
    conv_rhs => rw [← Nat.add_sub_of_le hb, add_nsmul, two_nsmul]
    abel

private lemma with_digit (hb : 2 ≤ b) (hp : 1 < p)
    (hl : Y b p N ≤ -(b:ℤ)^2) (hr : (b:ℤ)^2 ≤ R b p k N)
    (x u z : ℤ) (hu : (u : ZMod p) ∈ seed b p N k)
    (lo : -(b:ℤ)^2 < z) (hi : z < (b:ℤ)^2)
    (he : (z : ZMod p) + (u : ZMod p) = b • (x : ZMod p)) :
    Witness b (seed b p N k) (x : ZMod p) := by
  by_cases hzx : (z : ZMod p) = x
  · rw [← hzx]
    exact interior hb hp z (by omega) (by omega)
  · have h0 : (0 : ZMod p) ∈ seed b p N k := by
      have := sq_nonneg (b : ℤ)
      simpa using mem_interval (b := b) (p := p) (N := N) (k := k) (z := 0)
        (by omega) (by omega)
    exact witness_of_three hb (mem_interval (z := z) (by omega) (by omega))
      hu h0 hzx (by simpa only [smul_zero, add_zero] using he)

private lemma jump_distinct (hb : 2 ≤ b) (hp : 1 < p) (hk : 2 ≤ k) (i : ℕ)
    (hne : (Y b p (i+k) : ZMod p) ≠ 0) :
    (Y b p i : ZMod p) ≠ Y b p (i+k) := by
  by_cases hi : i = 0
  · subst i
    simpa [Y,q] using hne.symm
  have hp' : 0 < p := by omega
  have hb' : 1 < b := by omega
  have hl : 1 < b ^ i := one_lt_pow₀ hb' hi
  have hk' : 1 < b ^ k := one_lt_pow₀ hb' (by omega)
  have hu := Nat.div_lt_self hp' hl
  have hq : 0 < p / b^i := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply hne
    simp [Y,q,pow_add,← Nat.div_div_eq_div_mul,hz]
  have hs : p / b^(i+k) < p / b^i := by
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact Nat.div_lt_self hq hk'
  intro he
  simp only [Y,q,Int.cast_neg,Int.cast_natCast,neg_inj,
    ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt (hs.trans hu)] at he
  exact hs.ne he.symm

theorem diagonal_seed (hn : Nat.log b p = N + 3) (hp : 1 < p) (hb : 2 ≤ b) (hk : 2 ≤ k) :
    Diagonal b (seed b p N k) := by
  have he := end_bounds hn (by omega) hb hk
  have hl := he.1.2
  have hr := he.2.1
  have hb' : (2:ℤ) ≤ b := by exact_mod_cast hb
  have hb2 : (b:ℤ) ≤ (b:ℤ)^2 := by nlinarith
  have h0 : (0 : ZMod p) ∈ seed b p N k := by
    simpa using mem_interval (b := b) (p := p) (N := N) (k := k) (z := 0)
      (by omega) (by omega)
  have hw0 : Witness b (seed b p N k) 0 := by
    simpa using interior (N := N) (k := k) hb hp 0 (by omega) (by omega)
  have hY : ∀ j < k, Witness b (seed b p N k) (Y b p j : ZMod p) := by
    rintro (_|j) hj
    · simpa [Y,q] using hw0
    · have hd := digit hb p j
      refine with_digit hb hp hl hr _ (Y b p j) (q b p j - b * q b p (j+1))
        (mem_Y (by omega)) (by omega) (by omega) ?_
      unfold Y
      rw [nsmul_eq_mul]
      push_cast
      ring
  have hR : ∀ i ≤ N, Witness b (seed b p N k) (R b p k i : ZMod p) := by
    rintro (_|i) hi
    · have hd := start hb hk p
      refine with_digit hb hp hl hr _ (Y b p (k-2)) _
        (mem_Y (by omega)) (lt_of_lt_of_le (by omega) hd.1) hd.2 ?_
      unfold Y R
      rw [nsmul_eq_mul, show q b p 0 = (p:ℤ) by simp [q], Nat.zero_add]
      push_cast
      rw [ZMod.natCast_self]
      ring
    · have hd := consecutive hb p k i
      refine with_digit hb hp hl hr _ (R b p k i) _ (mem_R (by omega)) hd.1 hd.2 ?_
      rw [nsmul_eq_mul]
      push_cast
      ring
  have hJ : ∀ a ≤ N / k, Witness b (seed b p N k) (Y b p (N%k + a*k) : ZMod p) := by
    rintro (_ | a) ha
    · rw [Nat.zero_mul, Nat.add_zero]
      exact hY _ (Nat.mod_lt _ (by omega))
    · have hil : N % k + a * k ≤ N :=
        calc
          _ ≤ N % k + (N / k) * k :=
            Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) _
          _ = _ := Nat.mod_add_div' N k
      rw [Nat.succ_mul, ← Nat.add_assoc]
      by_cases hne : (Y b p (N%k + a*k+k) : ZMod p) = 0
      · rwa [hne]
      refine witness_of_three hb (mem_Y_jump (a := a) (by omega)) (mem_R hil)
        h0 (jump_distinct hb hp hk _ hne) ?_
      simp only [smul_zero, add_zero, Y, R, nsmul_eq_mul]
      push_cast
      ring
  intro x hx
  change Witness b (seed b p N k) x
  simp only [seed, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hx
  rcases hx with ((⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨z, ⟨zl,zu⟩, rfl⟩
  · exact hR i (by omega)
  · exact hY j hj
  · exact hJ a (by omega)
  · rcases zl.eq_or_lt with ez | hz
    · rw [← ez]
      simpa only [Nat.mod_add_div'] using hJ (N / k) le_rfl
    · rcases zu.eq_or_lt with ez | hz'
      · rw [ez]; exact hR N le_rfl
      · exact interior hb hp z hz hz'

private lemma seed_card_bound (hn : Nat.log b p = N + 3) (hp : 1 < p)
    (hb : 2 ≤ b) (hN : 1 ≤ N) :
    ((seed b p N (Nat.sqrt N + 1)).card : ℝ) ≤
       Real.logb b p + 2 * Real.sqrt (Real.logb b p) + 2 * (b : ℝ)^4 := by
  have hs : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr hN
  have hq : N / (Nat.sqrt N + 1) < Nat.sqrt N + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (Nat.lt_succ_sqrt N)
  have hcard : (seed b p N (Nat.sqrt N + 1)).card ≤ Nat.log b p + 2 * Nat.sqrt N + 2*b^4 := by
    have h := seed_card_le hn (by omega) hb (show 2 ≤ Nat.sqrt N + 1 by omega)
    omega
  have hlog := Real.natLog_le_logb p b
  have hr : (Nat.sqrt N : ℝ) ≤ Real.sqrt (Real.logb b p) := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ hlog
    exact_mod_cast (Nat.sqrt_le' N).trans (show N ≤ Nat.log b p by omega)
  calc
    _ ≤ ((Nat.log b p : ℝ) + 2 * Nat.sqrt N + 2*(b:ℝ)^4) := by exact_mod_cast hcard
    _ ≤ _ := by linarith

private lemma full_diagonal [NeZero p] (hp : 1 < p) (hb : 2 ≤ b) :
    Diagonal b (Finset.univ : Finset (ZMod p)) := by
  have : Fact (1 < p) := ⟨hp⟩
  intro x _
  refine witness_of_three hb (Finset.mem_univ (x+1)) (Finset.mem_univ (x-1))
    (Finset.mem_univ x) ?_ ?_
  · exact fun h => one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
  · conv_rhs => rw [← Nat.add_sub_of_le hb, add_nsmul, two_nsmul]
    abel

/-- The additive remainder in the number of seed elements is at most 2b⁴. -/
theorem small_set (hb : 2 ≤ b) (hp : b < p) :
    ∃ C : Finset (ZMod p), C.Nonempty ∧ Diagonal b C ∧
      (C.card : ℝ) ≤ Real.logb b p + 2 * Real.sqrt (Real.logb b p) + 2 * (b:ℝ)^4 := by
  have hp' : 1 < p := by omega
  by_cases hl : b^4 ≤ p
  · have hlog : 4 ≤ Nat.log b p := Nat.le_log_of_pow_le hb hl
    let N := Nat.log b p - 3
    have hn : Nat.log b p = N + 3 := by unfold N; omega
    have hs : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
    have hk : 2 ≤ Nat.sqrt N + 1 := by omega
    exact ⟨seed b p N (Nat.sqrt N+1), ⟨_,mem_R (Nat.zero_le _)⟩,
      diagonal_seed hn hp' hb hk,seed_card_bound hn hp' hb (by omega)⟩
  · have : NeZero p := ⟨by omega⟩
    refine ⟨Finset.univ,Finset.univ_nonempty,full_diagonal hp' hb,?_⟩
    have hlog : 0 ≤ Real.logb b p :=
      Real.logb_nonneg (by exact_mod_cast (show 1 < b by omega))
        (by exact_mod_cast (show 1 ≤ p by omega))
    rw [Finset.card_univ, ZMod.card]
    have hlt : (p:ℝ) < (b:ℝ)^4 := by exact_mod_cast (show p < b^4 by omega)
    linarith [Real.sqrt_nonneg (Real.logb b p), Nat.cast_nonneg (α:=ℝ) p]

end Progressions

/-- The two upper bounds of Theorem 8.1 hold simultaneously. -/
theorem diagonal_upper {b p : ℕ} (hb : 2 ≤ b) (hp : b < p) :
    ∃ C : Finset (ZMod p), C.Nonempty ∧ Diagonal b C ∧
      (C.card : ℝ) ≤ Real.logb b p + 2 * Real.sqrt (Real.logb b p) + 2 * (b:ℝ)^4 ∧
      ((C+C).card : ℝ) ≤ (Real.logb b p)^2/2 +
        2 * Real.logb b p * Real.sqrt (Real.logb b p) +
        (2*(b:ℝ)^4 + 4)^2 * Real.logb b p := by
  obtain ⟨C,hc,hd,hs⟩ := Progressions.small_set hb hp
  refine ⟨C,hc,hd,hs,?_⟩
  let T := Real.logb b p
  let K := 2*(b:ℝ)^4
  have hk : 0 ≤ K := by unfold K; positivity
  have ht : 1 ≤ T := by
    have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have h := Real.logb_le_logb_of_le hb' (lt_trans zero_lt_one hb')
      (by exact_mod_cast hp.le : (b:ℝ) ≤ p)
    rwa [Real.logb_self_eq_one hb'] at h
  have hsq := Real.sq_sqrt (show 0 ≤ T by linarith)
  have hr : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have hcard : 2 * ((C+C).card : ℝ) ≤ (C.card : ℝ) * (C.card+1 : ℝ) := by
    exact_mod_cast card_add_self_le C
  have hquad : (C.card : ℝ) * (C.card+1 : ℝ) ≤
      (T + 2 * Real.sqrt T + K) * (T + 2 * Real.sqrt T + K + 1) :=
    mul_le_mul hs (add_le_add_left hs 1) (by positivity) (le_trans (by positivity) hs)
  have h1 := mul_le_mul_of_nonneg_left hr hk
  have h2 := le_mul_of_one_le_right hk ht
  have h3 := le_mul_of_one_le_right (sq_nonneg K) ht
  change ((C+C).card : ℝ) ≤ T^2/2 + 2*T*Real.sqrt T + (K+4)^2*T
  linarith only [hcard.trans hquad,ht,hsq,hr,h1,h2,h3,hk,sq_nonneg K]

end Green27
