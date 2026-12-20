import Green27.Assembly

/-! From the rows of the two frequency classes to the bound at the
maximizing length. The two applications of the walk have different degrees. -/

open Real Finset
open scoped Pointwise
universe u v
noncomputable section
namespace Green27
open Walk

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

def mixedDegree (b : ℕ) : ℕ := 6 * budget (b+1) 24 + 2*(b+1)
def primaryDegree (b : ℕ) : ℕ := mixedDegree b + 5
def errorDegree (b : ℕ) : ℕ := 6 * budget (primaryDegree b) 12 + 2 * primaryDegree b

def walkCost (c : ℕ) (H : ℝ) : ℝ := 4 * (3 * (budget c H : ℝ) + 1)^2
def levelCost (b : ℕ) : ℝ := max (walkCost (b+1) 24) (walkCost (primaryDegree b) 12)

theorem levelCost_pos (b : ℕ) : 0 < levelCost b := by
  unfold levelCost walkCost
  exact lt_max_of_lt_left (by positivity)

def errorLength (s : Finset ℕ) (b t : ℕ) : ℕ :=
  t + ((∑ j ∈ s, (2^j)^(mixedDegree b)*t) + ∑ j ∈ s, (2^j)^(errorDegree b)*t)

private lemma charge {c t j b : ℕ} {H : ℝ} {A Z : Finset G}
    (hc : walkCost c H ≤ levelCost b)
    (h : log Z.card ≤ 4 * (3 * (budget c H : ℝ) + 1)^2 *
      log (t • A).card * (1 + log ((2^j:ℕ):ℝ))^2 / √((2^j:ℕ):ℝ)) :
    log Z.card ≤ levelCost b * E A t * psi j := by
  have he : 0 ≤ E A t := log_natCast_nonneg _
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc he) (psi_nonneg j)))
  unfold walkCost E psi
  rw [← mul_div_assoc]

lemma symm_higher (s : Finset ℕ) (F : ℕ → Finset G) (j : ℕ)
    (h : ∀ i, -(F i) = F i) : -higher s F j = higher s F j := by
  unfold higher
  rw [← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [← neg_nsmul, h i]

lemma zero_higher (s : Finset ℕ) (F : ℕ → Finset G) (j : ℕ)
    (h : ∀ i, 0 ∈ F i) : (0:G) ∈ higher s F j := by
  unfold higher
  generalize s.filter (j ≤ ·) = a
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [sum_insert hi]
    simpa using add_mem_add (zero_mem_nsmul (n:=4) (h i)) ih

lemma signed_neg (B : Finset G) : -signed B = signed B := by
  have h (z : G) (hz : z ∈ signed B) : -z ∈ signed B := by
    rcases mem_insert.mp hz with rfl | h
    · simp [signed]
    rcases mem_union.mp h with h | h
    · exact mem_insert_of_mem (mem_union_right _ (neg_mem_neg h))
    · obtain ⟨y,hy,rfl⟩ := mem_neg.mp h
      rw [neg_neg]
      exact mem_insert_of_mem (mem_union_left _ hy)
  ext z
  constructor
  · intro hz
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hz
    exact h y hy
  · intro hz
    exact mem_neg.mpr ⟨_,h z hz,neg_neg z⟩

variable {L : Type v} [Fintype L] [DecidableEq L] [Nonempty L]

/-- Frequencies, mixed rows and representative formulas before the
walks. The first-output groups in a mixed row need only satisfy the
three numerical bounds in Section 5.4. -/
structure TableData (L : Type v) [Fintype L] [DecidableEq L]
    (A : Finset G) (k t J b : ℕ) (C : ℝ) where
  I : Finset L
  x : L → G
  table : Table L
  R : Finset G
  Rzero : 0 ∈ R
  Rsymm : -R = R
  rows : TableBounds I x table R
  alph : Fintype.card L ≤ 3*k^2
  labels : ∀ l, x l ∈ A
  s : Finset ℕ
  large : ∀ i ∈ s, J ≤ i
  small : ∀ i ∈ s, 2^i ≤ t
  B : ℕ → Finset G
  pool : Finset L
  pool_ne : pool.Nonempty
  size : ℕ
  size_pos : 0 < size
  pool_le : pool.card ≤ 3*size
  mixed : let F := fun i => signed (band I x table k t (2^i))
          ∀ j ∈ s, ∀ d ∈ B j, d ≠ 0 →
            ∃ (i y : L) (q : ℕ) (U V : Finset L) (a : L → L) (e : L → pool),
              (d = x i - x y ∨ -d = x i - x y) ∧ Oriented I table i V a (fun l => (e l).val) ∧
              (∀ l ∈ V, a l ∈ U) ∧ (∀ l ∈ U, x l - x y ∈ higher s F j) ∧ 2^j ≤ q ∧
              U.card * q^3 ≤ 2*t ∧ Fintype.card L * q^3 ≤ 3*(t*size) ∧ size*2^j ≤ V.card*q^3
  Q : Finset G
  X : Finset G
  r : ℕ
  extra : ℕ
  n : ℕ → ℕ
  terms : ∀ j ∈ s, n j ≤ (2^j)^b
  extra_le : ∀ j ∈ s, extra ≤ (2^j)^b*t
  reps : (Q.card:ℝ) ≤ C*t*((k:ℝ)/t)^2
  forms : A ⊆ Q + R + r • X + ∑ j ∈ s, n j • (signed (band I x table k t (2^j)) + B j)
  external : E X (r*t) ≤ E A t/4 + C*t*(1+log ((k:ℝ)/t)) +
    2 * ∑ j ∈ s, E (signed (band I x table k t (2^j))) extra
  marks : ((s.card:ℝ)+1) * E R (errorLength s b t) ≤ t


namespace TableData
variable {A : Finset G} {k t J b : ℕ} {C : ℝ}
    (d : TableData L A k t J b C)

def F (j : ℕ) := signed (band d.I d.x d.table k t (2^j))

omit [Nonempty L] in
lemma freq {j : ℕ} (hJ : 10 ≤ J) (hj : j ∈ d.s) : 2 ≤ 2^j := by
  have hj' := d.large j hj
  exact Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ j by omega)

lemma deg_le (b : ℕ) : b ≤ mixedDegree b := by unfold mixedDegree; omega

lemma mixed_images (ha : 0 ∈ A) (hs : AtScale A k t) (hJ : 10 ≤ J) :
    ∃ (Z : ℕ → Finset G) (l : ℕ → ℕ), ∀ j ∈ d.s,
      (d.n j*t) • d.B j ⊆ Z j + l j • (d.R + higher d.s d.F j) ∧
      log (Z j).card ≤ levelCost b * E A t * psi j ∧ l j ≤ (2^j)^(mixedDegree b)*t := by
  have : Nonempty d.pool := d.pool_ne.to_subtype
  have hp : ∀ j ∈ d.s, ∃ (Z : Finset G) (l : ℕ),
      (d.n j*t) • d.B j ⊆ Z + l • (d.R + higher d.s d.F j) ∧
      log Z.card ≤ levelCost b * E A t * psi j ∧ l ≤ (2^j)^(mixedDegree b)*t := by
    intro j hj
    have hw := d.freq hJ hj
    have hn : d.n j*t ≤ (b+1)*(2^j)^(b+1)*t :=
      Nat.mul_le_mul_right _ ((d.terms j hj).trans
        ((Nat.pow_le_pow_right (by omega : 0 < 2^j) (Nat.le_succ b)).trans
          (Nat.le_mul_of_pos_left _ (by omega))))
    have ho : 0 ∈ d.R + higher d.s d.F j := by
      simpa using add_mem_add d.Rzero (zero_higher d.s d.F j (fun i => mem_insert_self _ _))
    have hsym : -(d.R + higher d.s d.F j) = d.R + higher d.s d.F j := by
      rw [neg_add,d.Rsymm,symm_higher d.s d.F j (fun i => signed_neg _)]
    obtain ⟨Z,l,hZ,hc,hl⟩ := mixed_cover d.pool A (d.B j) (higher d.s d.F j) t (2^j)
      (d.n j*t) (b+1) d.size d.rows hw (d.small j hj) hn d.size_pos d.pool_le
      ha d.labels ho (fun _ hm => hsym ▸ neg_mem_neg hm) (d.mixed j hj)
      (fun i hi ht => hs.2.2 i hi (ht.trans hs.2.1))
    exact ⟨Z,l,hZ,charge (le_max_left _ _) hc,hl⟩
  choose! Z l h using hp
  exact ⟨Z,l,h⟩

def need (l : ℕ → ℕ) (j : ℕ) := demand d.s (fun i => d.n i*t) l j

lemma primary_images (ha : 0 ∈ A) (hs : AtScale A k t) (hJ : 10 ≤ J) (l : ℕ → ℕ)
    (hl : ∀ i ∈ d.s, l i ≤ (2^i)^(mixedDegree b)*t) :
    ∃ (Y : ℕ → Finset G) (m : ℕ → ℕ), ∀ j ∈ d.s,
      max (d.need l j) d.extra • d.F j ⊆ Y j + m j • d.R ∧
      log (Y j).card ≤ levelCost b * E A t * psi j ∧ m j ≤ (2^j)^(errorDegree b)*t := by
  have hp : ∀ j ∈ d.s, ∃ (Y : Finset G) (m : ℕ),
      max (d.need l j) d.extra • d.F j ⊆ Y + m • d.R ∧
      log Y.card ≤ levelCost b * E A t * psi j ∧ m ≤ (2^j)^(errorDegree b)*t := by
    intro j hj
    have hw := d.freq hJ hj
    have hpow : 0 < 2^j := by omega
    have hj' := d.large j hj
    have hn := Nat.mul_le_mul_right t ((d.terms j hj).trans (Nat.pow_le_pow_right hpow (deg_le b)))
    have hu : max (d.need l j) d.extra ≤ primaryDegree b*(2^j)^(primaryDegree b)*t := by
      rw [mul_assoc (primaryDegree b)]
      apply le_trans _ (Nat.le_mul_of_pos_left _ (by unfold primaryDegree; omega))
      exact max_le ((demand_le (q:=j) (by omega) hn hl).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpow (by unfold primaryDegree; omega))))
        ((d.extra_le j hj).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpow
          (by unfold primaryDegree; have := deg_le b; omega))))
    obtain ⟨Y,m,hY,hc,hm⟩ := frequent_cover A k t (2^j) _ _ d.rows d.alph hw
      (d.small j hj) hu ha d.labels d.Rzero (fun _ he => d.Rsymm ▸ neg_mem_neg he)
      (fun i hi ht => hs.2.2 i hi (ht.trans hs.2.1))
    exact ⟨Y,m,hY,charge (le_max_right _ _) hc,hm⟩
  choose! Y m h using hp
  exact ⟨Y,m,h⟩

theorem decompose (ha : 0 ∈ A) (hs : AtScale A k t) (hJ : 10 ≤ J) (d : TableData L A k t J b C) :
    Nonempty (Decomposition A k t J (levelCost b) C) := by
  obtain ⟨Z,l,hl⟩ := d.mixed_images ha hs hJ
  obtain ⟨Y,m,hm⟩ := d.primary_images ha hs hJ l (fun i hi => (hl i hi).2.2)
  let u := t + ((∑ j ∈ d.s, l j) + ∑ j ∈ d.s, m j)
  have hlen : u ≤ errorLength d.s b t :=
    Nat.add_le_add_left (Nat.add_le_add (sum_le_sum (fun i hi => (hl i hi).2.2))
      (sum_le_sum (fun i hi => (hm i hi).2.2))) _
  have hmono (v : ℕ) (hv : v ≤ u) : E d.R v ≤ E d.R (errorLength d.s b t) :=
    log_mono (nsmul_subset_nsmul (Subset.refl _) d.Rzero (hv.trans hlen))
  have hcost := d.marks
  rw [add_mul,one_mul] at hcost
  have hnon : 0 ≤ E d.R (errorLength d.s b t) := log_natCast_nonneg _
  have hF (j : ℕ) : 0 ∈ d.F j := mem_insert_self _ _
  refine ⟨⟨d.s,d.Q,d.R,d.X,d.F,d.B,Z,Y,d.n,l,m,d.r,d.extra,d.large,d.reps,d.forms,
    fun j hj => (hl j hj).1,?_,fun j hj => (hl j hj).2.1,fun j hj => (hm j hj).2.1,
    ?_,d.external,?_,?_⟩⟩
  · intro j hj
    exact (nsmul_subset_nsmul (Subset.refl _) (hF j) (le_max_left (d.need l j) d.extra)).trans
      (hm j hj).1
  · exact (hmono u le_rfl).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) d.s.card])
  · intro j hj
    have h := (nsmul_subset_nsmul (Subset.refl _) (hF j)
      (le_max_right (d.need l j) d.extra)).trans (hm j hj).1
    exact (log_mono h).trans ((log_add _ _).trans (add_le_add (hm j hj).2.1 le_rfl))
  · have h : (∑ i ∈ d.s, E d.R (m i)) ≤ d.s.card • E d.R (errorLength d.s b t) := by
      apply sum_le_card_nsmul
      intro i hi
      apply hmono
      have : m i ≤ ∑ j ∈ d.s, m j := single_le_sum (fun j _ => Nat.zero_le (m j)) hi
      unfold u
      omega
    rw [nsmul_eq_mul] at h
    linarith

end TableData

/-- The numerical degree b is independent of the frequency cutoff J.
The alphabet can have any positive finite cardinality. -/
def HasTables : Prop :=
  ∃ b : ℕ, ∀ J : ℕ, 10 ≤ J → ∃ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (Γ : Type u) [AddCommGroup Γ] [Finite Γ] [DecidableEq Γ],
      1 < Nat.card Γ → Odd (Nat.card Γ) →
      ∀ (A : Finset Γ), 0 ∈ A → NoUniqueSums A → N ≤ A.card →
        4 * (K A.card : ℝ) < log (Nat.card Γ).minFac →
        ∀ t : ℕ, AtScale A (K A.card) t →
          (K A.card : ℝ) < E A t * √((K A.card : ℝ)/t) →
          (K A.card : ℝ)/t ≤ (log A.card)^2 →
          ∃ S : Finset Γ, S.Nonempty ∧ Nonempty (TableData S A (K A.card) t J b C)

theorem decompositions_of_tables (h : HasTables.{u}) : HasDecompositions.{u} := by
  obtain ⟨b,h⟩ := h
  refine ⟨levelCost b,levelCost_pos b,?_⟩
  intro J hJ
  obtain ⟨N,C,hC,h⟩ := h J hJ
  refine ⟨N,C,hC,?_⟩
  intro Γ _ _ _ hn ho A ha hu hN hp t hs ht hlog
  obtain ⟨S,hS,⟨d⟩⟩ := h Γ hn ho A ha hu hN hp t hs ht hlog
  have : Nonempty S := hS.to_subtype
  exact d.decompose ha hs hJ

theorem group_order_of_tables (h : HasTables.{u}) : GroupOrder.{u} :=
  group_order_of_decompositions (decompositions_of_tables h)

theorem prime_order_of_tables (h : HasTables.{0}) : PrimeOrder :=
  prime_order_of_group_order (group_order_of_tables h)

end Green27
