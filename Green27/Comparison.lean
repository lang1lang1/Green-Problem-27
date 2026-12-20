import Green27.Extremal
import NUSLean.Main

/-! Comparison with Xinjie He's near-quadratic lower bound. -/

namespace Green27

/-- Ordered coordinates modulo exchange agree with two-element multisets. -/
theorem nus_iff_multiset {G : Type*} [AddCommGroup G] (A : Finset G) :
    NoUniqueSums A ↔ NUS.HasNoUniqueSum A := by
  constructor
  · intro h t ht
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp ht.1
    obtain ⟨c,hc,d,hd,he,hn⟩ := h a (ht.2 a (by simp)) b (ht.2 b (by simp))
    refine ⟨{c,d},⟨rfl,?_⟩,?_,?_⟩
    · simpa using (show c ∈ A ∧ d ∈ A from ⟨hc,hd⟩)
    · exact fun e => hn (NUS.multiset_pair_eq_pair.mp e.symm)
    · simpa only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] using he.symm
  · intro h a ha b hb
    obtain ⟨u,hu,hn,he⟩ := h {a,b} ⟨rfl,by simp [ha,hb]⟩
    obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp hu.1
    refine ⟨c,hu.2 c (by simp),d,hu.2 d (by simp),?_,?_⟩
    · simpa only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] using he.symm
    · exact fun e => hn (NUS.multiset_pair_eq_pair.mpr e).symm

lemma m_eq_multiset (p : ℕ) : m p = NUS.m p := by
  simp only [m,minimum,NUS.m,nus_iff_multiset]

/-- The comparison theorem is uniform over the primes. -/
theorem known_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ m p ∧
      (m p : ℝ) ≤ C * (Real.log p)^2 := by
  obtain ⟨c,hc,N,hlo⟩ := NUS.m_lower_bound
  obtain ⟨C,hC,hup⟩ := prime_upper
  refine ⟨c,C,hc,hC,max N 3,?_⟩
  intro p hp hn
  obtain ⟨A,hA,h,le⟩ := hup p hp (by omega)
  refine ⟨?_,(Nat.cast_le.mpr (minimum_le hA h)).trans le⟩
  rw [m_eq_multiset]
  exact hlo p ⟨hp⟩ (by omega)

/-- The rectangle step in a minimal prime-order example, from the
determinant bound on an invariant rectangle. -/
theorem leaving_rectangle {p n : ℕ} [Fact p.Prime] (S : NUS.MinimalNUS p n)
    (μ : S.Pairing) (I J : Finset (Fin n)) (hi : I.Nonempty) (hj : J.Nonempty)
    (hd : Disjoint I J) (hsmall : 2^(I.card + J.card - 2) < p) :
    ∃ t ∈ NUS.MinimalNUS.rectangle I J, μ.μ t ∉ NUS.MinimalNUS.rectangle I J := by
  by_contra! hn
  exact hsmall.not_ge (NUS.MinimalNUS.clean_rectangle S μ I J hi hj hd hn)

end Green27
