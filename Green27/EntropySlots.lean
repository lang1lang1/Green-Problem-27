import Green27.EntropyPartner

/-! Joint point masses of partner positions from a one-step conditional bound. -/

open Finset
open scoped Classical
noncomputable section
namespace Green27.Entropy

variable {Ω V A : Type*} [Fintype Ω] [DecidableEq V] [DecidableEq A] {n : ℕ}

def cylinder (B : Finset Ω) (U : ℕ → Ω → V) (S : Finset ℕ) (ω₀ : Ω) :=
  B.filter fun ω => ∀ i ∈ S, U i ω = U i ω₀

/-- After any specified values of earlier slots, each value at the
next position has conditional probability at most q. -/
def Sequential (P : Walk.Law Ω) (B : Finset Ω) (U : ℕ → Ω → V) (n : ℕ) (q : ℝ) :=
  ∀ i < n, ∀ S ⊆ range i, ∀ ω₀,
    ∑ ω ∈ cylinder B U (insert i S) ω₀, P.p ω ≤ q * ∑ ω ∈ cylinder B U S ω₀, P.p ω

variable {P : Walk.Law Ω} {B : Finset Ω} {U : ℕ → Ω → V} {q : ℝ}

theorem Sequential.cylinder_bound (h : Sequential P B U n q) (hq : 0 ≤ q)
    (S : Finset ℕ) (hs : S ⊆ range n) (ω₀ : Ω) :
    ∑ ω ∈ cylinder B U S ω₀, P.p ω ≤ q ^ S.card * ∑ ω ∈ B, P.p ω := by
  induction n generalizing S with
  | zero =>
    have he : S = ∅ := by simpa using hs
    simp [he,cylinder]
  | succ m ih =>
    have h' : Sequential P B U m q :=
      fun i hi => h i (by omega)
    by_cases hm : m ∈ S
    · let R := S.erase m
      have hr : R ⊆ range m := by
        intro i hi
        obtain ⟨hne,him⟩ := mem_erase.mp hi
        have := mem_range.mp (hs him)
        exact mem_range.mpr (by omega)
      have hstep := h m (by omega) R hr ω₀
      have hle := hstep.trans (mul_le_mul_of_nonneg_left (ih h' R hr) hq)
      have he : insert m R = S := insert_erase hm
      rw [he,← mul_assoc, ← pow_succ',
        show R.card+1 = S.card by unfold R; exact card_erase_add_one hm] at hle
      exact hle
    · apply ih h'
      intro i hi
      have hi' := mem_range.mp (hs hi)
      exact mem_range.mpr (lt_of_le_of_ne (by omega) (fun e => hm (e ▸ hi)))

theorem Sequential.atom {T : Type*} [DecidableEq T]
    (h : Sequential P univ U n q) (hq : 0 ≤ q)
    (S : Finset ℕ) (hs : S ⊆ range n) (Z : Ω → T)
    (hz : ∀ ω ω', Z ω = Z ω' → ∀ i ∈ S, U i ω = U i ω') (z : T) :
    mass P Z z ≤ q ^ S.card := by
  by_cases hne : ∃ ω, Z ω = z
  · obtain ⟨ω₀,rfl⟩ := hne
    have hc := h.cylinder_bound hq S hs ω₀
    rw [P.total,mul_one] at hc
    apply le_trans _ hc
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun ω hω => mem_filter.mpr ⟨mem_univ _, hz _ _ (mem_filter.mp hω).2⟩
    · exact fun ω _ _ => (P.positive ω).le
  · have hn : ∀ ω, Z ω ≠ z := not_exists.mp hne
    have hm : mass P Z z = 0 := by simp [mass,hn]
    rw [hm]
    exact pow_nonneg hq _

namespace Path

private lemma separated {i j : Fin n} (hc : edgeColor i = edgeColor j) (hn : i ≠ j) :
    i.val ≠ j.val ∧ i.val ≠ j.val+1 ∧ i.val+1 ≠ j.val ∧ i.val+1 ≠ j.val+1 := by
  have hij : i.val ≠ j.val := fun e => hn (Fin.ext e)
  unfold edgeColor at hc
  have h₁ := parity_step i.val
  have h₂ := parity_step j.val
  constructor
  · exact hij
  refine ⟨fun e => h₂ (e ▸ hc),fun e => h₁ ((congrArg parity e).trans hc.symm),by omega⟩

/-- Edges of the same parity have disjoint sets of path positions,
so the three, four and five-position bounds apply without replacement
of the partner law by an independent model. -/
theorem slot_bounds (first last : A → V) (J : Fin n → Ω → A) (v : Ω → V)
    (hf : Follows first last J v)
    (h : Sequential P univ (fun m ω => vertex last J v ω m) (n+1) q)
    (hq : 0 ≤ q) :
    SlotBounds P first J edgeColor q := by
  let W := fun m ω => vertex last J v ω m
  have one {i : Fin n} {ω ω' : Ω} (he : first (J i ω) = first (J i ω')) :
      W i.val ω = W i.val ω' :=
    (vertex_at hf ω i).1.trans (he.trans (vertex_at hf ω' i).1.symm)
  have two {i : Fin n} {ω ω' : Ω} (he : J i ω = J i ω') :
      W i.val ω = W i.val ω' ∧ W (i.val+1) ω = W (i.val+1) ω' :=
    ⟨one (congrArg first he),
      (vertex_at hf ω i).2.trans ((congrArg last he).trans (vertex_at hf ω' i).2.symm)⟩
  constructor
  · intro i j hc hn t
    obtain ⟨h₁,h₂,h₃,h₄⟩ := separated hc hn
    let S : Finset ℕ := {i.val,j.val,j.val+1}
    have hs : S ⊆ range (n+1) := by simp [S,insert_subset_iff]
    have hcard : S.card = 3 := by simp [S,h₁,h₂]
    rw [← hcard]
    apply h.atom hq S hs
    intro ω ω' he r hr
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    simp only [S,mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact one hi
    · exact (two hj).1
    · exact (two hj).2
  · intro i j hc hn t
    obtain ⟨h₁,h₂,h₃,h₄⟩ := separated hc hn
    let S : Finset ℕ := {i.val,i.val+1,j.val,j.val+1}
    have hs : S ⊆ range (n+1) := by simp [S,insert_subset_iff]
    have hcard : S.card = 4 := by simp [S,h₁,h₂,h₃]
    rw [← hcard]
    apply h.atom hq S hs
    intro ω ω' he r hr
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    simp only [S,mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (two hi).1
    · exact (two hi).2
    · exact (two hj).1
    · exact (two hj).2
  · intro i j k hij hik h₁ h₂ h₃ t
    obtain ⟨a₁,a₂,-,-⟩ := separated hij h₁
    obtain ⟨a₃,a₄,-,-⟩ := separated hik h₂
    obtain ⟨a₅,a₆,a₇,a₈⟩ := separated (hij.symm.trans hik) h₃
    let S : Finset ℕ := {i.val,j.val,j.val+1,k.val,k.val+1}
    have hs : S ⊆ range (n+1) := by simp [S,insert_subset_iff]
    have hcard : S.card = 5 := by simp [S,a₁,a₂,a₃,a₄,a₅,a₆,a₇]
    rw [← hcard]
    apply h.atom hq S hs
    intro ω ω' he r hr
    obtain ⟨hi,hjk⟩ := Prod.mk.inj he
    obtain ⟨hj,hk⟩ := Prod.mk.inj hjk
    simp only [S,mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact one hi
    · exact (two hj).1
    · exact (two hj).2
    · exact (two hk).1
    · exact (two hk).2

lemma fixed_path (first last : A → V) (J : Fin n → Ω → A) (v : Ω → V)
    (hn : 0 < n) (hf : Follows first last J v)
    (h : Sequential P univ (fun m ω => vertex last J v ω m) (n+1) q)
    (hq : 0 ≤ q) (t : Fin n → A) :
    mass P (fun ω i => J i ω) t ≤ q ^ (n+1) := by
  apply le_trans _ (le_of_eq (congrArg (q ^ ·) (card_range (n+1))))
  apply h.atom hq (range (n+1)) Subset.rfl
  intro ω ω' he i hi
  have e : v ω = v ω' := by
    have he₀ := congrArg first (congrFun he ⟨0,hn⟩)
    rw [hf, hf] at he₀
    simpa using he₀
  unfold vertex
  split
  · exact congrArg last (congrFun he _)
  · exact e

open scoped Pointwise

/-- The path estimate from the one-step conditional law. The parameter N
is the number of independent choices of the two matching permutations. -/
theorem partner_of_steps {L G : Type*} [Fintype V] [Fintype A] [Fintype L]
    [DecidableEq L] [AddCommGroup G] [DecidableEq G]
    (P : Walk.Law Ω) (first last : A → V) (out : A → Bool → L)
    (J : Fin n → Ω → A) (v : Ω → V) (Y : Ω → Slot (Fin n) → L)
    (π : Ω → Equiv.Perm (Slot (Fin n)))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = out (J i ω) b)
    (hc : ∀ ω u, edgeColor (π ω u).1 = edgeColor u.1)
    (hn : 0 < n) (hf : Follows first last J v) {Δ N : ℝ}
    (h : Bounds first out Δ) (hq : 0 < q) (hd : 0 ≤ Δ) (hN : 0 < N)
    (hs : Sequential P univ (fun m ω => vertex last J v ω m) (n+1) q)
    (hπ : ∀ ω, mass P (record J π) (record J π ω) ≤
        mass P (fun ω i => J i ω) (fun i => J i ω) / N)
    (x : V → G) (y : L → G) (ε : A → G) (F : Finset G)
    (h0 : 0 ∈ F) (he : ∀ a, ε a ∈ F)
    (ht : ∀ a, x (first a) + x (last a) = y (out a true) + y (out a false) + ε a) :
    H P (partnerSum x last J v) ≤
      2 * n * Real.log (Fintype.card L) - Real.log (N / q^(n+1)) + Real.log (Fintype.card V) +
      n * Real.log (budget n (Fintype.card A) (Fintype.card L) q Δ) +
      2 * Real.log (((Fintype.card V)^2 * (n • F).card : ℕ) : ℝ) := by
  apply partner_entropy P first last out J v Y π hy hc hf h (slot_bounds first last J v hf hs hq.le)
    hq.le hd (by positivity) _ x y ε F h0 he ht
  intro ω
  apply (hπ ω).trans
  rw [one_div, inv_div]
  exact div_le_div_of_nonneg_right (fixed_path first last J v hn hf hs hq.le _) hN.le

end Path

end Green27.Entropy
