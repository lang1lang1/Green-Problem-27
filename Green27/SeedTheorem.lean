import Green27.Clique
import Green27.Progressions
import Green27.Extremal

/-!
# Theorem 8.1 and Corollary 8.2

Both minimum problems use the same constraint on the ordered b-term sums.
Only their objectives differ. All bounds below have explicit remainders.
-/

namespace Green27
open scoped Pointwise
noncomputable section

def seedMin (b p : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ A : Finset (ZMod p), A.Nonempty ∧ Diagonal b A ∧ A.card = n}

def sumsetMin (b p : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ A : Finset (ZMod p), A.Nonempty ∧ Diagonal b A ∧ (A+A).card = n}

variable {b p : ℕ}

theorem Diagonal.ternary {G : Type*} [AddCommGroup G] {A : Finset G}
    (h : Diagonal 3 A) : Ternary A := by
  intro x hx
  obtain ⟨m, hm, hs, hmem, y, hy, hne⟩ := h x hx
  obtain ⟨u,v,w,rfl⟩ := Multiset.card_eq_three.mp hm
  refine ⟨u,hmem _ (by simp),v,hmem _ (by simp),w,hmem _ (by simp),?_,?_⟩
  · simpa [three_nsmul, add_assoc] using hs.symm
  · rintro ⟨rfl,rfl,rfl⟩
    simp_all

theorem Diagonal.two_le_card {G : Type*} [AddCommGroup G] {A : Finset G}
    (h : Diagonal b A) (ha : A.Nonempty) : 2 ≤ A.card := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨_, _, _, hm, y, hy, hne⟩ := h x hx
  exact Finset.one_lt_card.mpr ⟨x,hx,y,hm y hy,hne.symm⟩

theorem seedMin_le {A : Finset (ZMod p)} (h : Diagonal b A) (ha : A.Nonempty) :
    seedMin b p ≤ A.card :=
  Nat.sInf_le (s := {n : ℕ | ∃ S : Finset (ZMod p), S.Nonempty ∧ Diagonal b S ∧ S.card = n})
    ⟨A,ha,h,rfl⟩

theorem sumsetMin_le {A : Finset (ZMod p)} (h : Diagonal b A) (ha : A.Nonempty) :
    sumsetMin b p ≤ (A+A).card :=
  Nat.sInf_le (s := {n : ℕ | ∃ S : Finset (ZMod p), S.Nonempty ∧ Diagonal b S ∧ (S+S).card = n})
    ⟨A,ha,h,rfl⟩

private theorem full_ternary (p : ℕ) (hp : 1 < p) :
    ∃ C : Finset (ZMod p), C.Nonempty ∧ Diagonal 3 C ∧ (C+C).card ≤ p := by
  have : Fact (1 < p) := ⟨hp⟩
  refine ⟨Finset.univ, Finset.univ_nonempty, Ternary.diagonal ?_, ?_⟩
  · intro x _
    refine ⟨x+1, Finset.mem_univ _, x-1, Finset.mem_univ _, x, Finset.mem_univ _,
      by abel, ?_⟩
    intro he
    exact one_ne_zero (add_left_cancel (he.1.trans (add_zero _).symm))
  · exact (Finset.card_le_univ _).trans (ZMod.card p).le

theorem seedMin_spec (hb : 2 ≤ b) (hp : b < p) :
    ∃ A : Finset (ZMod p), A.Nonempty ∧ Diagonal b A ∧ A.card = seedMin b p := by
  obtain ⟨A,ha,h,_⟩ := diagonal_upper hb hp
  exact Nat.sInf_mem
    (s := {n : ℕ | ∃ S : Finset (ZMod p), S.Nonempty ∧ Diagonal b S ∧ S.card = n})
    ⟨_, A, ha, h, rfl⟩

theorem sumsetMin_spec (hb : 2 ≤ b) (hp : b ≤ p) :
    ∃ A : Finset (ZMod p), A.Nonempty ∧ Diagonal b A ∧ (A+A).card = sumsetMin b p := by
  have hex : ∃ A : Finset (ZMod p), A.Nonempty ∧ Diagonal b A := by
    rcases hp.eq_or_lt with rfl|h
    · have : Fact (1 < b) := ⟨hb⟩
      refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
      intro x _
      refine ⟨Multiset.replicate b (x+1), by simp, ?_, fun _ _ => Finset.mem_univ _,
        x+1, Multiset.mem_replicate.mpr ⟨by omega,rfl⟩, ?_⟩
      · simp [nsmul_eq_mul]
      · intro e
        exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))
    · obtain ⟨A,ha,hD,_⟩ := diagonal_upper hb h
      exact ⟨A,ha,hD⟩
  obtain ⟨A,ha,h⟩ := hex
  exact Nat.sInf_mem
    (s := {n : ℕ | ∃ S : Finset (ZMod p), S.Nonempty ∧ Diagonal b S ∧ (S+S).card = n})
    ⟨_, A, ha, h, rfl⟩

/-- Theorem 8.1. -/
theorem seed_theorem (b p : ℕ) (hb : 2 ≤ b) (hp : p.Prime) (hlarge : max 3 b < p) :
    let T := Real.logb b p
    (1 + T ≤ (seedMin b p : ℝ) ∧
      (seedMin b p : ℝ) ≤ T + 2 * Real.sqrt T + 2 * (b:ℝ)^4) ∧
    (1 + T * (T + Clique.alpha b) / 2 ≤ (sumsetMin b p : ℝ) ∧
      (sumsetMin b p : ℝ) ≤ T^2/2 + 2*T*Real.sqrt T + (2*(b:ℝ)^4 + 4)^2*T) := by
  have : Fact p.Prime := ⟨hp⟩
  have hl := max_lt_iff.mp hlarge
  obtain ⟨A,ha,hA,ea⟩ := seedMin_spec hb hl.2
  obtain ⟨B,hb',hB,eb⟩ := sumsetMin_spec hb hl.2.le
  obtain ⟨D,hd,hD,hsize,hsum⟩ := diagonal_upper hb hl.2
  exact ⟨⟨by rw [← ea]; exact hA.logb_le_card ha hb,
      (Nat.cast_le.mpr (seedMin_le hD hd)).trans hsize⟩,
    ⟨by rw [← eb]; exact hB.sumset_lower hb' hb hl.1,
      (Nat.cast_le.mpr (sumsetMin_le hD hd)).trans hsum⟩⟩

private theorem triple_card (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p)
    {C : Finset (ZMod p)} (hc : 2 ≤ C.card) : 3 ≤ (C+C).card := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hc
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega)))
  have hxy : x+x ≠ y+y := by
    rw [← two_mul,← two_mul]
    exact fun e => hne (mul_left_cancel₀ h2 e)
  have hx' : x+x ≠ x+y := fun e => hne (add_left_cancel e)
  have hy' : x+y ≠ y+y := fun e => hne (add_right_cancel e)
  have hs : {x+x,x+y,y+y} ⊆ C+C := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.add_mem_add hx hx,Finset.add_mem_add hx hy,Finset.add_mem_add hy hy⟩
  have hle := Finset.card_le_card hs
  rwa [Finset.card_insert_of_notMem (by simp [hx',hxy]), Finset.card_pair hy'] at hle

theorem m_le_ternary (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : m p ≤ sumsetMin 3 p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨C,hc,hD,e⟩ := sumsetMin_spec (by decide) h3
  rw [← e]
  have hcard := hD.two_le_card hc
  rcases h3.eq_or_lt with rfl|hlt
  · obtain ⟨A,hA,_,_⟩ := prime_spec 3 hp le_rfl
    have hle : A.card ≤ 3 := (Finset.card_le_univ _).trans (ZMod.card _).le
    rw [← hA]
    exact hle.trans (triple_card _ hp le_rfl hcard)
  exact minimum_le (hcard.trans Finset.card_le_card_add_self) (ternary_add_self hlt hD.ternary)

theorem ternary_sumset_upper (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    (sumsetMin 3 p : ℝ) ≤ (Real.logb 3 p)^2/2 + 2 * Real.logb 3 p * Real.sqrt (Real.logb 3 p)
      + 2000 * Real.logb 3 p := by
  let T := Real.logb 3 p
  have ht : (1:ℝ) ≤ T := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 3) (by norm_num : (0:ℝ) < 3)
      (by exact_mod_cast h3 : (3:ℝ) ≤ p)
    rwa [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 3)] at h
  by_cases hp81 : 81 ≤ p
  · obtain ⟨C, hc, hd, hs⟩ := small_ternary_set p hp81
    have hle := sumsetMin_le hd.diagonal (Finset.card_pos.mp (show 0 < C.card by omega))
    refine (Nat.cast_le.mpr hle).trans ?_
    have hsq := Real.sq_sqrt (show 0 ≤ T by linarith)
    have hr : Real.sqrt T ≤ T := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have hcard : 2 * ((C+C).card : ℝ) ≤ (C.card : ℝ) * (C.card+1 : ℝ) := by
      exact_mod_cast card_add_self_le C
    have hquad : (C.card : ℝ) * (C.card+1 : ℝ) ≤
        (T + 2 * Real.sqrt T + 54) * (T + 2 * Real.sqrt T + 54 + 1) :=
      mul_le_mul hs (add_le_add_left hs 1) (by positivity) (le_trans (by positivity) hs)
    change ((C+C).card : ℝ) ≤ T^2/2 + 2*T*Real.sqrt T + 2000*T
    linarith only [hcard.trans hquad, ht, hr, hsq]
  · obtain ⟨A,ha,hD,hc⟩ := full_ternary p hp.one_lt
    have hle := (sumsetMin_le hD ha).trans hc
    have hr : (sumsetMin 3 p : ℝ) < 81 := by
      exact_mod_cast (show sumsetMin 3 p < 81 by omega)
    have ht' : 0 ≤ T := by linarith
    change (sumsetMin 3 p : ℝ) ≤ T^2/2 + 2*T*Real.sqrt T + 2000*T
    linarith [sq_nonneg T, mul_nonneg ht' (Real.sqrt_nonneg T)]

/-- Corollary 8.2. -/
theorem ternary_corollary (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    let T := Real.logb 3 p
    m p ≤ sumsetMin 3 p ∧
    (sumsetMin 3 p : ℝ) ≤ T^2/2 + 2*T*Real.sqrt T + 2000*T ∧
    (3 < p → ∀ C : Finset (ZMod p), C.Nonempty → Ternary C →
      (T+1)*(T+2)/2 ≤ ((C+C).card : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨m_le_ternary p hp h3,ternary_sumset_upper p hp h3,
    fun hlt _ hc ht => ht.sumset_lower hc hlt⟩

end
end Green27
