import Green27.EntropyPath

/-! Recovering the sum of partner labels from either matching of the path. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Green27.Entropy
namespace Path

variable {Ω A V L G : Type*} [AddCommGroup G] {n : ℕ}

def parity (i : ℕ) := decide (i % 2 = 0)

def edgeColor (i : Fin n) := parity i.val

lemma parity_step (i : ℕ) : parity (i+1) ≠ parity i := by
  unfold parity
  simp
  omega

def vertex (last : A → V) (J : Fin n → Ω → A) (v : Ω → V) (ω : Ω) (m : ℕ) : V :=
  if h : 0 < m ∧ m ≤ n then last (J ⟨m-1,by omega⟩ ω) else v ω

lemma vertex_at {first last : A → V} {J : Fin n → Ω → A} {v : Ω → V}
    (hf : Follows first last J v) (ω : Ω) (i : Fin n) :
    vertex last J v ω i.val = first (J i ω) ∧ vertex last J v ω (i.val+1) = last (J i ω) := by
  unfold vertex
  rw [hf i ω]
  constructor
  · split <;> split <;> first | rfl | omega
  · rw [dite_eq_left ⟨Nat.succ_pos _, i.isLt⟩]
    rfl

def partnerSum (x : V → G) (last : A → V) (J : Fin n → Ω → A) (v : Ω → V) (ω : Ω) :=
  x (v ω) + ∑ i, x (last (J i ω))

def selected (b : Bool) (m : ℕ) (x : G) := if parity m = b then x else 0

def endpoint (x : V → G) (b : Bool) (n : ℕ) (s t : V) :=
  x s - selected b 0 (x s) + selected b n (x t)

/-- A telescoping sum leaves only the two possible unmatched endpoints. -/
lemma matching_sum {first last : A → V} {J : Fin n → Ω → A} {v : Ω → V}
    (x : V → G) (hf : Follows first last J v) (b : Bool) (ω : Ω) :
    partnerSum x last J v ω =
      (∑ i, if edgeColor i = b then x (first (J i ω)) + x (last (J i ω)) else 0) +
      endpoint x b n (v ω) (vertex last J v ω n) := by
  let f m := selected b m (x (vertex last J v ω m))
  have he (i : Fin n) : (if edgeColor i = b then x (first (J i ω)) + x (last (J i ω)) else 0)
        - x (last (J i ω)) = f i.val - f (i.val+1) := by
    obtain ⟨h₁,h₂⟩ := vertex_at hf ω i
    dsimp [f,selected,edgeColor]
    rw [h₁,h₂]
    have e := parity_step i.val
    by_cases h : parity i.val = b
    · have he' : parity (i.val+1) ≠ b := by rwa [← h]
      simp [h,he']
    · have he' : parity (i.val+1) = b := by
        cases h₁ : parity i.val <;> cases h₂ : parity (i.val+1) <;> cases b <;> simp_all
      simp [h,he']
  have htel := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun m => f m - f (m+1)), sum_range_sub'] at htel
  have hzero : f 0 = selected b 0 (x (v ω)) := by simp [f,vertex]
  rw [hzero] at htel
  unfold partnerSum endpoint
  change _ = _ + (_ - _ + f n)
  rw [show (∑ i, if edgeColor i = b then x (first (J i ω)) + x (last (J i ω)) else 0)
      = selected b 0 (x (v ω)) - f n + (∑ i, x (last (J i ω))) from sub_eq_iff_eq_add.mp htel]
  abel

def letterSum (y : L → G) (Y : Ω → Slot (Fin n) → L) (b : Bool) (ω : Ω) :=
  ∑ a : Slot (Fin n), if edgeColor a.1 = b then y (Y ω a) else 0

def residue (ε : A → G) (last : A → V) (v : Ω → V) (J : Fin n → Ω → A)
    (b : Bool) (ω : Ω) :=
  (v ω,vertex last J v ω n,∑ i, if edgeColor i = b then ε (J i ω) else (0 : G))

lemma matching_identity (x : V → G) (y : L → G) (ε : A → G)
    (first last : A → V) (out : A → Bool → L)
    (J : Fin n → Ω → A) (v : Ω → V)
    (Y : Ω → Slot (Fin n) → L) (π : Ω → Equiv.Perm (Slot (Fin n)))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = out (J i ω) b)
    (hc : ∀ ω u, edgeColor (π ω u).1 = edgeColor u.1)
    (hf : Follows first last J v)
    (he : ∀ a, x (first a) + x (last a) = y (out a true) + y (out a false) + ε a)
    (b : Bool) (ω : Ω) :
    partnerSum x last J v ω = letterSum y Y b ω + (residue ε last v J b ω).2.2 +
      endpoint x b n (residue ε last v J b ω).1 (residue ε last v J b ω).2.1 := by
  rw [matching_sum x hf b ω]
  congr 1
  unfold letterSum
  rw [← Equiv.sum_comp (π ω) (fun a => if edgeColor a.1 = b then y (Y ω a) else 0),
    Fintype.sum_prod_type]
  dsimp only [residue]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [hc,hy,he]
  split <;> simp

variable [DecidableEq V] [DecidableEq L] [DecidableEq G] [Fintype V] [Fintype Ω]

omit [Fintype Ω] [Fintype V] [DecidableEq G] [DecidableEq L] [DecidableEq V] in
lemma letterSum_eq (y : L → G) (Y : Ω → Slot (Fin n) → L) (b : Bool)
    {ω ω' : Ω} (h : half edgeColor b Y ω = half edgeColor b Y ω') :
    letterSum y Y b ω = letterSum y Y b ω' := by
  apply sum_congr rfl
  intro a _
  split
  · next e => exact congrArg y (congrFun h ⟨a,e⟩)
  · rfl

lemma residue_card (ε : A → G) (last : A → V) (v : Ω → V) (J : Fin n → Ω → A)
    (b : Bool) (F : Finset G) (hf : 0 ∈ F) (he : ∀ a, ε a ∈ F) :
    (outcomes (residue ε last v J b)).card ≤ (Fintype.card V)^2 * (n • F).card := by
  have hsub : outcomes (residue ε last v J b) ⊆
      (univ : Finset V) ×ˢ ((univ : Finset V) ×ˢ (n • F)) := by
    intro t ht
    obtain ⟨ω,-,rfl⟩ := mem_image.mp ht
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,?_⟩⟩
    have hm (i : Fin n) : (if edgeColor i = b then ε (J i ω) else (0 : G)) ∈ F := by
      split <;> first | exact hf | apply he
    exact mem_nsmul.mpr ⟨(fun i => ⟨_,hm i⟩), by rw [List.sum_ofFn]; rfl⟩
  exact (card_le_card hsub).trans (by rw [card_product,card_product,card_univ,sq,mul_assoc])

variable [Fintype A] [Fintype L] [DecidableEq A]

/-- The finite partner-sum bound. D is the reciprocal maximum atom for
the path and its two permutations. The last term includes both endpoints
and one accumulated error per matching. -/
theorem partner_entropy (P : Walk.Law Ω) (first last : A → V) (out : A → Bool → L)
    (J : Fin n → Ω → A) (v : Ω → V) (Y : Ω → Slot (Fin n) → L)
    (π : Ω → Equiv.Perm (Slot (Fin n)))
    (hy : ∀ ω i b, Y ω (π ω (i,b)) = out (J i ω) b)
    (hc : ∀ ω u, edgeColor (π ω u).1 = edgeColor u.1)
    (hf : Follows first last J v) {Δ q D : ℝ} (h : Bounds first out Δ)
    (hp : SlotBounds P first J edgeColor q) (hq : 0 ≤ q) (hd : 0 ≤ Δ)
    (hD : 0 < D) (hprob : ∀ ω, mass P (record J π) (record J π ω) ≤ 1 / D)
    (x : V → G) (y : L → G) (ε : A → G) (F : Finset G)
    (h0 : 0 ∈ F) (he : ∀ a, ε a ∈ F)
    (ht : ∀ a, x (first a) + x (last a) = y (out a true) + y (out a false) + ε a) :
    H P (partnerSum x last J v) ≤
      2 * n * Real.log (Fintype.card L) - Real.log D + Real.log (Fintype.card V) +
      n * Real.log (budget n (Fintype.card A) (Fintype.card L) q Δ) +
      2 * Real.log (((Fintype.card V)^2 * (n • F).card : ℕ) : ℝ) := by
  have dec (b : Bool) (ω ω' : Ω) (hl : half edgeColor b Y ω = half edgeColor b Y ω')
      (hr : residue ε last v J b ω = residue ε last v J b ω') :
      partnerSum x last J v ω = partnerSum x last J v ω' := by
    have hrec := matching_identity x y ε first last out J v Y π hy hc hf ht b
    rw [hrec ω,hrec ω',letterSum_eq y Y b hl,hr]
  have hq' := path_information P first last out J v edgeColor Y π hy hc hf h hp hq hd hD hprob
  have hr (b : Bool) := Real.log_le_log
    (Nat.cast_pos.mpr (outcome_card_pos P (residue ε last v J b)))
    (Nat.cast_le.mpr (residue_card ε last v J b F h0 he))
  apply (two_matchings P _ _ _ _ _ (dec true) (dec false)).trans
  rw [two_mul (Real.log _), ← add_assoc]
  exact add_le_add (add_le_add hq' (hr true)) (hr false)

end Path

end Green27.Entropy
