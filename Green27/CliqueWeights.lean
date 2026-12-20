import Green27.Incidence
import Green27.CliqueDefs
import Mathlib.Tactic.Ring

/-!
# Counting multisets supported on a clique

Use the full alphabet of b multiplicities at a vertex that admits a double.
At every other vertex at most two choices are possible. For b ≥ 3 the rational
exponent 7/11 bounds the logarithm of two and suffices for the degree estimate.
-/

noncomputable section
namespace Green27.Clique

variable {ι : Type*} [DecidableEq ι] {F : Finset (Multiset ι)} {i : ι} {b : ℕ}

def capacity (b : ℕ) (F : Finset (Multiset ι)) (i : ι) : ℕ :=
  if cost F i = 1 then 2 else b

def weight (b : ℕ) (F : Finset (Multiset ι)) (i : ι) : ℝ :=
  if cost F i = 1 ∧ b ≠ 2 then 7/11 else 1

def degree (b : ℕ) (F : Finset (Multiset ι)) (i : ι) : ℝ :=
  ∑ j ∈ neighbors F i, weight b F j

def Bounded (b : ℕ) (F : Finset (Multiset ι)) : Prop :=
  ∀ s ∈ F, ∀ i, s.count i < b

theorem Bounded.avoid (hb : Bounded b F) (i : ι) :
    Bounded b (avoid F i) := fun s hs => hb s (Finset.mem_filter.mp hs).1

theorem Bounded.no_double (h : Bounded 2 F) (i : ι) : ({i,i} : Multiset ι) ∉ F := by
  intro hi
  have ht := h _ hi i
  simp at ht

theorem cost_cases (F : Finset (Multiset ι)) (i : ι) : cost F i = 1 ∨ cost F i = 2 := by
  unfold cost
  split <;> simp

theorem cost_one : cost F i = 1 ↔ ({i,i} : Multiset ι) ∉ F := by
  unfold cost
  split <;> simp_all

theorem cost_two : cost F i = 2 ↔ ({i,i} : Multiset ι) ∈ F := by
  unfold cost
  split <;> simp_all

theorem weight_nonneg (b : ℕ) (F : Finset (Multiset ι)) (i : ι) : 0 ≤ weight b F i := by
  unfold weight
  split <;> norm_num

theorem weight_le (b : ℕ) (F : Finset (Multiset ι)) (i : ι) : weight b F i ≤ 1 := by
  unfold weight
  split <;> norm_num

theorem binary_weight (F : Finset (Multiset ι)) (i : ι) : weight 2 F i = 1 := by
  simp [weight]

theorem degree_nonneg (b : ℕ) (F : Finset (Multiset ι)) (i : ι) : 0 ≤ degree b F i :=
  Finset.sum_nonneg fun j _ => weight_nonneg b F j

theorem capacity_le (hb : 2 ≤ b) (F : Finset (Multiset ι)) (i : ι) :
    (capacity b F i : ℝ) ≤ (b : ℝ) ^ weight b F i := by
  by_cases h : cost F i = 1
  · rw [capacity, ite_eq_left h]
    by_cases h₂ : b = 2
    · subst b; rw [binary_weight,Real.rpow_one]
    rw [weight, ite_eq_left ⟨h,h₂⟩]
    have hb3 : (3:ℝ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 3) hb3
      (by norm_num : (0:ℝ) ≤ 7/11))
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 11 ≠ 0 by decide)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (3:ℝ)), show (7:ℝ)/11*(11:ℕ) = (7:ℕ) by
      norm_num, Real.rpow_natCast]
    norm_num
  · simp [capacity,weight,h]

private theorem card_box (F : Finset (Multiset ι)) (V : Finset ι) (l r : ι → ℕ)
    (hs : ∀ s ∈ F, ∀ i ∈ s, i ∈ V)
    (ht : ∀ s ∈ F, ∀ i ∈ V, l i ≤ s.count i ∧ s.count i < r i) :
    F.card ≤ ∏ i ∈ V, (r i - l i) := by
  let g : ↥F → (i : V) → Fin (r i.val - l i.val) :=
    fun s i => ⟨s.val.count i.val - l i.val, by
      have := ht s.val s.property i.val i.property
      omega⟩
  have hgi : Function.Injective g := by
    intro s t he
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro i
    by_cases hi : i ∈ V
    · have he' : s.val.count i - l i = t.val.count i - l i :=
        congrArg Fin.val (congrFun he ⟨i,hi⟩)
      have := ht s.val s.property i hi
      have := ht t.val t.property i hi
      omega
    · rw [Multiset.count_eq_zero.mpr (fun h => hi (hs _ s.property _ h)),
        Multiset.count_eq_zero.mpr (fun h => hi (hs _ t.property _ h))]
  have h := Fintype.card_le_of_injective g hgi
  rw [Fintype.card_coe, Fintype.card_pi, Finset.univ_eq_attach] at h
  rw [← Finset.prod_attach V (fun i => r i - l i)]
  simpa only [Fintype.card_fin] using h

theorem count_lt_capacity (hf : Hereditary F) (hc : Bounded b F)
    {s : Multiset ι} (hs : s ∈ F) (i : ι) : s.count i < capacity b F i := by
  unfold capacity
  split
  · rename_i he
    by_contra! h
    have hm := hf s hs _ (Multiset.le_count_iff_replicate_le.mp h)
    exact cost_one.mp he (by simpa [Multiset.replicate_succ] using hm)
  · exact hc s hs i

theorem family_bound (hf : Hereditary F) (hc : Bounded b F) :
    F.card ≤ ∏ i ∈ vertices F, capacity b F i := by
  simpa using card_box F (vertices F) (fun _ => 0) (capacity b F)
    (fun s hs i hi => mem_vertices.mpr ⟨s,hs,hi⟩)
    (fun _ hs i _ => ⟨Nat.zero_le _,count_lt_capacity hf hc hs i⟩)

theorem through_bound (hf : Hereditary F) (hc : Bounded b F) (i : ι) :
    (through F i).card ≤ (capacity b F i - 1) * ∏ j ∈ neighbors F i, capacity b F j := by
  let l := fun j => if j = i then 1 else 0
  have h := card_box (through F i) (insert i (neighbors F i)) l (capacity b F) (by
    intro s hs j hj
    obtain ⟨hsF, hi⟩ := Finset.mem_filter.mp hs
    by_cases hji : j = i
    · exact Finset.mem_insert.mpr (.inl hji)
    · exact Finset.mem_insert.mpr (.inr (mem_neighbors.mpr ⟨hji,pair_mem hf hsF hi hj hji⟩)))
    (by
      intro s hs j _
      obtain ⟨hsF,hi⟩ := Finset.mem_filter.mp hs
      refine ⟨?_,count_lt_capacity hf hc hsF j⟩
      unfold l
      split
      · rename_i hji; subst j; exact Multiset.count_pos.mpr hi
      · exact Nat.zero_le _)
  rw [Finset.prod_insert (self_not_neighbor F i), show l i = 1 by simp [l]] at h
  have he : ∏ j ∈ neighbors F i, (capacity b F j - l j) =
      ∏ j ∈ neighbors F i, capacity b F j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [l, (mem_neighbors.mp hj).1]
  rwa [he] at h

theorem product_bound (hb : 2 ≤ b) (F : Finset (Multiset ι)) (V : Finset ι) :
    ((∏ i ∈ V, capacity b F i : ℕ) : ℝ) ≤ (b:ℝ) ^ (∑ i ∈ V, weight b F i) := by
  have hpos : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  rw [Nat.cast_prod, Real.rpow_sum_of_pos hpos]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => capacity_le hb F i)

theorem through_real_bound (hb : 2 ≤ b) (hf : Hereditary F) (hc : Bounded b F) (i : ι) :
    ((through F i).card : ℝ) ≤ ((b:ℝ) ^ weight b F i - 1) * (b:ℝ) ^ degree b F i := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (through_bound hf hc i)
  have hpos : 1 ≤ capacity b F i := by unfold capacity; split <;> omega
  rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at h
  have hca := capacity_le hb F i
  have hr : 1 ≤ (capacity b F i : ℝ) := by exact_mod_cast hpos
  exact h.trans (mul_le_mul (sub_le_sub_right hca _) (product_bound hb F _)
    (by positivity) (by linarith))

/-- The contribution of one vertex to the weighted degree sum. -/
theorem local_degree (hn : (neighbors F i).Nonempty) (b : ℕ) :
    weight b F i * (degree b F i + weight b F i + alpha b)
      ≤ 2 * (cost F i : ℝ) + (neighbors F i).card := by
  have hd : degree b F i ≤ (neighbors F i).card := by
    calc
      _ ≤ ∑ _ ∈ neighbors F i, (1:ℝ) := Finset.sum_le_sum fun j _ => weight_le b F j
      _ = _ := by simp
  have hc := cost_cases F i
  by_cases hb2 : b = 2
  · subst b
    rw [binary_weight]
    have hpos : (1:ℝ) ≤ cost F i := by exact_mod_cast (show 1 ≤ cost F i by omega)
    simp only [alpha, ite_true]
    linarith
  · rw [alpha, ite_eq_right hb2]
    obtain hc | hc := hc
    · rw [weight, ite_eq_left ⟨hc,hb2⟩, hc, Nat.cast_one]
      have hn' : (1:ℝ) ≤ (neighbors F i).card := by
        exact_mod_cast Finset.card_pos.mpr hn
      linarith
    · rw [weight, ite_eq_right (show ¬(cost F i = 1 ∧ b ≠ 2) by omega), hc]
      push_cast
      linarith

theorem deletion_bound (hf : Hereditary F) (hi : i ∈ vertices F)
    (hn : (neighbors F i).Nonempty) (b : ℕ) :
    ((lowLevels (avoid F i)).card : ℝ) + quad b (weight b F i) +
      weight b F i * degree b F i ≤ (lowLevels F).card := by
  have h := local_degree hn b
  have hmul : weight b F i * degree b F i ≤ (neighbors F i).card := by
    calc
      _ ≤ 1 * degree b F i := mul_le_mul_of_nonneg_right (weight_le b F i) (degree_nonneg _ _ _)
      _ ≤ ∑ _ ∈ neighbors F i, (1:ℝ) := by
        rw [one_mul]
        exact Finset.sum_le_sum fun j _ => weight_le b F j
      _ = _ := by simp
  rw [delete_cost hf hi]
  push_cast
  unfold quad
  linarith

end Green27.Clique
