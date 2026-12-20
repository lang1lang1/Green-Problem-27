import Green27.WalkRounds

/-!
A random slot in each of two independent lists. The first slot replaces X
by Y₁, and the second replaces 0 by Y₂. In particular the letters within
a planted pair may be dependent. Only the background lists are independent.
-/

open Finset Function
open scoped Pointwise

namespace Green27.Walk

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

namespace Law

def mean (p : Law α) (f : α → ℝ) : ℝ := ∑ a, p.p a * f a

lemma mono (p : Law α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    p.mean f ≤ p.mean g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.positive _).le

lemma eq (p : Law α) {f g : α → ℝ} (h : ∀ a, f a = g a) :
    p.mean f = p.mean g := congrArg _ (funext h)

lemma nonneg (p : Law α) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ p.mean f :=
  sum_nonneg fun a _ => mul_nonneg (p.positive a).le (h a)

lemma const (p : Law α) (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, p.total, one_mul]

lemma add (p : Law α) (f g : α → ℝ) :
    p.mean (fun a => f a + g a) = p.mean f + p.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mul_right (p : Law α) (f : α → ℝ) (c : ℝ) :
    p.mean (fun a => f a * c) = p.mean f * c := by
  simp only [mean, ← mul_assoc, sum_mul]

lemma mul_left (p : Law α) (c : ℝ) (f : α → ℝ) :
    p.mean (fun a => c * f a) = c * p.mean f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma exchange (p : Law α) (q : Law β) (f : α → β → ℝ) :
    p.mean (fun a => q.mean (f a)) = q.mean (fun b => p.mean (fun a => f a b)) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

def prod (p : Law α) (q : Law β) : Law (α × β) where
  p z := p.p z.1 * q.p z.2
  positive _ := mul_pos (p.positive _) (q.positive _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, q.total, mul_one, p.total]

lemma prod_mean (p : Law α) (q : Law β) (f : α × β → ℝ) :
    (p.prod q).mean f = p.mean (fun a => q.mean (fun b => f (a,b))) := by
  simp only [mean, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

lemma separable (p : Law α) (q : Law β) (f : α → ℝ) (g : β → ℝ) :
    (p.prod q).mean (fun z => f z.1 * g z.2) = p.mean f * q.mean g := by
  simp only [prod_mean, mul_left, mul_right]

variable (k : ℕ)

def iid (p : Law α) : Law (Fin k → α) where
  p x := ∏ i, p.p (x i)
  positive _ := prod_pos fun _ _ => p.positive _
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (a : α) => p.p a)]
    simp only [p.total, prod_const_one]

def uniform [NeZero k] : Law (Fin k) where
  p _ := (k : ℝ)⁻¹
  positive _ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  total := by simp [nsmul_eq_mul, (NeZero.ne k)]

def sample [NeZero k] (p : Law α) : Law (Fin k × (Fin k → α)) :=
  (uniform k).prod (p.iid k)

variable {k}

private def swapSlot (i : Fin k) : (α × (Fin k → α)) ≃ (α × (Fin k → α)) where
  toFun z := (z.2 i, update z.2 i z.1)
  invFun z := (z.2 i, update z.2 i z.1)
  left_inv z := by simp
  right_inv z := by simp

private lemma mass_swap (p : Law α) (i : Fin k) (z : α × (Fin k → α)) :
    (p.prod (p.iid k)).p z = (p.prod (p.iid k)).p (swapSlot i z) := by
  change p.p z.1 * (∏ j, p.p (z.2 j)) =
    p.p (z.2 i) * ∏ j, p.p (update z.2 i z.1 j)
  rw [← mul_prod_erase univ (fun j => p.p (z.2 j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => p.p (update z.2 i z.1 j)) (mem_univ i),
      update_self, mul_left_comm]
  congr 2
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

variable [DecidableEq α]

def hit (p : Law α) (x a : α) := if x = a then (p.p a)⁻¹ else 0

lemma hit_nonneg (p : Law α) (x a : α) : 0 ≤ p.hit x a := by
  unfold hit
  split
  · exact (inv_pos.mpr (p.positive a)).le
  · exact le_rfl

private lemma hit_mean (p : Law α) (a : α) (f : α → ℝ) :
    p.mean (fun z => p.hit z a * f z) = f a := by
  simp [mean, hit, ite_mul, mul_ite, ← mul_assoc, (p.positive a).ne']

private lemma fixed_slot (p : Law α) (i : Fin k) (a : α) (f : (Fin k → α) → ℝ) :
    (p.iid k).mean (fun x => f (update x i a)) =
    (p.iid k).mean (fun x => p.hit (x i) a * f x) := by
  let P := p.prod (p.iid k)
  let g (z : α × (Fin k → α)) := p.hit z.1 a * f (update z.2 i z.1)
  calc
    _ = P.mean g := by
      simp only [P, prod_mean, g, mul_left]
      exact (p.hit_mean a (fun t => (p.iid k).mean (fun x => f (update x i t)))).symm
    _ = P.mean (fun z => g (swapSlot i z)) := by
      symm
      exact Fintype.sum_equiv (swapSlot i) _ _ fun z => by rw [show P.p z = P.p _ from p.mass_swap i z]
    _ = _ := by
      simp only [P, prod_mean, g, swapSlot, Equiv.coe_fn_mk, update_idem, update_eq_self, const]

private lemma iid_hit (p : Law α) (i : Fin k) (a : α) :
    (p.iid k).mean (fun x => p.hit (x i) a) = 1 := by
  simpa only [mul_one, const] using (p.fixed_slot i a (fun _ => 1)).symm

variable [NeZero k]

def score (p : Law α) (x : Fin k → α) (a : α) := (uniform k).mean (fun i => p.hit (x i) a)

lemma score_nonneg (p : Law α) (x : Fin k → α) (a : α) : 0 ≤ p.score x a :=
  (uniform k).nonneg fun i => p.hit_nonneg (x i) a

def plant (z : Fin k × (Fin k → α)) (a : α) := update z.2 z.1 a

lemma plant_mean (p : Law α) (a : α) (f : (Fin k → α) → ℝ) :
    (p.sample k).mean (fun z => f (plant z a)) =
      (p.iid k).mean (fun x => p.score x a * f x) := by
  simp only [sample, prod_mean, plant, fixed_slot]
  rw [exchange]
  simp only [score, mul_right]

lemma overlap (p : Law α) (a b : α) :
    (p.sample k).mean (fun z => p.score (plant z a) b) ≤
      1 + (k : ℝ)⁻¹ * p.hit a b := by
  rw [sample, prod_mean]
  conv_rhs => rw [← (uniform k).const (1 + _)]
  apply mono
  intro i
  unfold score
  rw [exchange]
  calc
    _ ≤ (uniform k).mean (fun j => 1 + if j = i then p.hit a b else 0) := by
      apply mono
      intro j
      by_cases h : j = i
      · simp [plant, h, const]
      · simp [plant, h, update_of_ne, iid_hit]
    _ = _ := by
      rw [add, const]
      simp [mean, uniform, mul_ite]

end Law

/-- The finite joint law of two maps on a probability space. -/
def joint [DecidableEq β] (P : Law α) (a b : α → β) (x y : β) : ℝ :=
  P.mean (fun z => if (a z, b z) = (x,y) then 1 else 0)

variable [DecidableEq β]

omit [Fintype β] in
lemma joint_nonneg (P : Law α) (a b : α → β) (x y : β) : 0 ≤ joint P a b x y := by
  apply P.nonneg
  intro z
  split <;> norm_num

omit [Fintype β] in
lemma joint_pos {P : Law α} {a b : α → β} {x y : β} (h : 0 < joint P a b x y) :
    ∃ z, a z = x ∧ b z = y := by
  by_contra! he
  have hh : joint P a b x y = 0 := by
    unfold joint
    conv_rhs => rw [← P.const 0]
    exact P.eq fun z => ite_eq_right (fun hz => (he z (Prod.mk.inj hz).1) (Prod.mk.inj hz).2)
  linarith

omit [Fintype β] in
lemma joint_flip (P : Law α) (a b : α → β) : flip (joint P a b) = joint P b a := by
  funext x y
  simp only [flip, joint, Prod.mk.injEq, and_comm]

lemma joint_mean (P : Law α) (a b : α → β) (f : β → ℝ) :
    ∑ x, (∑ y, joint P a b x y) * f x = P.mean (fun z => f (a z)) := by
  simp only [joint, Law.mean, Prod.mk.injEq, ite_and, mul_ite, mul_zero, mul_one]
  simp_rw [sum_comm (s := univ) (t := (univ : Finset α))]
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

lemma joint_total (P : Law α) (a b : α → β) : ∑ x, ∑ y, joint P a b x y = 1 := by
  simpa only [mul_one, Law.const] using joint_mean P a b (fun _ => 1)

/-- Densities can be identified by testing against arbitrary functions. -/
private lemma moment_eq (P : Law α) (π : Law β) (a b : α → β) (d : β → ℝ)
    (h : ∀ f : β → ℝ, P.mean (fun z => f (a z)) = π.mean (fun x => d x * f x)) :
    moment π (joint P a b) = P.mean (fun z => d (a z)) := by
  have hd : density π (joint P a b) = d := by
    funext x
    have he := h (fun y => if y = x then 1 else 0)
    rw [← joint_mean P a b (fun y => if y = x then 1 else 0)] at he
    simp [Law.mean, mul_ite] at he
    exact (div_eq_iff (π.positive x).ne').mpr (by rw [he, mul_comm])
  rw [h]
  simp only [moment, hd, sq, Law.mean]

variable {W : Type*} [Fintype W] [DecidableEq α]

/-- Bounds for the two marginals and the joint density of a pair of letters
relative to two fixed reference laws. -/
structure Spread (P : Law W) (p : Law α) (q : Law β)
    (a : W → α) (b : W → β) (k : ℕ) (C : ℝ) : Prop where
  first : ∀ x, P.mean (fun w => p.hit (a w) x) ≤ C * k
  second : ∀ y, P.mean (fun w => q.hit (b w) y) ≤ C * k
  pair : ∀ x y, P.mean (fun w => p.hit (a w) x * q.hit (b w) y) ≤ C * k ^ 2

variable (k : ℕ) [NeZero k]

abbrev State (α β : Type*) := (Fin k → α) × (Fin k → β)

abbrev Sample (W α β : Type*) :=
  W × ((Fin k × (Fin k → α)) × (Fin k × (Fin k → β)))

def slots (p : Law α) (q : Law β) : Law (State k α β) :=
  (p.iid k).prod (q.iid k)

def experiment (P : Law W) (p : Law α) (q : Law β) : Law (Sample k W α β) :=
  P.prod ((p.sample k).prod (q.sample k))

variable {k}

def insertPair (a : W → α) (b : W → β) (z : Sample k W α β) : State k α β :=
  (Law.plant z.2.1 (a z.1), Law.plant z.2.2 (b z.1))

def ratio (P : Law W) (p : Law α) (q : Law β) (a : W → α) (b : W → β)
    (x : State k α β) : ℝ :=
  P.mean (fun w => p.score x.1 (a w) * q.score x.2 (b w))

private lemma insertPair_mean (P : Law W) (p : Law α) (q : Law β)
    (a : W → α) (b : W → β) (f : State k α β → ℝ) :
    (experiment k P p q).mean (fun z => f (insertPair a b z)) =
      (slots k p q).mean (fun x => ratio P p q a b x * f x) := by
  simp only [ratio, ← Law.mul_right, experiment, insertPair]
  rw [Law.exchange (slots k p q) P, Law.prod_mean]
  apply P.eq
  intro w
  rw [Law.prod_mean, slots, Law.prod_mean]
  rw [p.plant_mean (a w) (fun u => (q.sample k).mean (fun v => f (u, Law.plant v (b w))))]
  apply Law.eq
  intro x
  rw [q.plant_mean (b w) (fun v => f (x, v)), ← Law.mul_left]
  simp only [mul_assoc]

private lemma pair_overlap {P : Law W} {p : Law α} {q : Law β}
    {a : W → α} {b : W → β} {C : ℝ} (h : Spread P p q a b k C)
    (x : α) (y : β) :
    P.mean (fun w => (1 + (k : ℝ)⁻¹ * p.hit (a w) x) * (1 + (k : ℝ)⁻¹ * q.hit (b w) y)) ≤
      1 + 3*C := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  calc
    _ = P.mean (fun w => 1 + (k : ℝ)⁻¹ * p.hit (a w) x + (k : ℝ)⁻¹ * q.hit (b w) y +
        ((k : ℝ)⁻¹)^2 * (p.hit (a w) x * q.hit (b w) y)) :=
      P.eq (fun w => by ring)
    _ ≤ 1 + (k : ℝ)⁻¹ * (C * k) + (k : ℝ)⁻¹ * (C * k) + ((k : ℝ)⁻¹)^2 * (C*k^2) := by
      rw [Law.add, Law.add, Law.add, Law.const, Law.mul_left, Law.mul_left, Law.mul_left]
      exact add_le_add (add_le_add (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (h.first x) (inv_pos.mpr hk).le))
        (mul_le_mul_of_nonneg_left (h.second y) (inv_pos.mpr hk).le))
        (mul_le_mul_of_nonneg_left (h.pair x y) (sq_nonneg _))
    _ = _ := by field_simp; ring

private lemma ratio_bound {P : Law W} {p : Law α} {q : Law β}
    {a : W → α} {b : W → β} {C : ℝ} (h : Spread P p q a b k C) :
    (experiment k P p q).mean (fun z => ratio P p q a b (insertPair a b z)) ≤ 1 + 3*C := by
  unfold ratio
  rw [Law.exchange]
  conv_rhs => rw [← P.const (1 + 3*C)]
  apply P.mono
  intro v
  apply le_trans _ (pair_overlap h (a v) (b v))
  rw [experiment, Law.prod_mean]
  apply P.mono
  intro w
  change ((p.sample k).prod (q.sample k)).mean
    (fun z => p.score (Law.plant z.1 (a w)) (a v) * q.score (Law.plant z.2 (b w)) (b v)) ≤ _
  rw [Law.separable (p.sample k) (q.sample k)
    (fun x => p.score (Law.plant x (a w)) (a v)) (fun y => q.score (Law.plant y (b w)) (b v))]
  have hn := (p.sample k).nonneg (fun z => p.score_nonneg (Law.plant z (a w)) (a v))
  exact mul_le_mul (p.overlap _ _) (q.overlap _ _)
    ((q.sample k).nonneg (fun z => q.score_nonneg (Law.plant z (b w)) (b v)))
    (hn.trans (p.overlap _ _))

/-- Second moment estimate obtained by counting the overlaps of two pairs of slots. -/
theorem insertion_moment {P : Law W} {p : Law α} {q : Law β}
    {a : W → α} {b : W → β} {C : ℝ} (h : Spread P p q a b k C)
    (y : Sample k W α β → State k α β) :
    moment (slots k p q) (joint (experiment k P p q) (insertPair a b) y) ≤ 1 + 3*C := by
  rw [moment_eq _ _ _ _ _ (insertPair_mean P p q a b)]
  exact ratio_bound h

variable {G : Type*} [AddCommGroup G]

def stateSum (v : α → G) (u : β → G) (z : State k α β) : G :=
  (∑ i, v (z.1 i)) + ∑ j, u (z.2 j)

omit [Fintype α] [DecidableEq α] [NeZero k] in
private lemma plant_sum (v : α → G) (x : Fin k × (Fin k → α)) (a : α) :
    ∑ i, v (Law.plant x a i) = v a + ∑ i ∈ univ.erase x.1, v (x.2 i) := by
  rw [← add_sum_erase _ _ (mem_univ x.1)]
  simp only [Law.plant, update_self]
  congr 1
  exact sum_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype W] [NeZero k] in
lemma state_change (v : α → G) (u : β → G) (a c : W → α) (b d : W → β)
    (z : Sample k W α β) :
    stateSum v u (insertPair c d z) - stateSum v u (insertPair a b z) =
      v (c z.1) + u (d z.1) - (v (a z.1) + u (b z.1)) := by
  simp only [stateSum, insertPair, plant_sum]
  abel

/-- Two random representations with a common background give an insertion. -/
def pairedInsertion (v : α → G) (u : β → G) (F : Set G) (δ : G)
    {P : Law W} {p : Law α} {q : Law β} {a c : W → α} {b d : W → β} {C : ℝ}
    (hminus : Spread P p q a b k C) (hplus : Spread P p q c d k C)
    (hδ : ∀ w, δ - (v (c w) + u (d w) - (v (a w) + u (b w))) ∈ F) :
    Insertion (slots k p q) (stateSum v u) F δ (2*(1+3*C)) where
  μ := joint (experiment k P p q) (insertPair a b) (insertPair c d)
  nonneg := joint_nonneg _ _ _
  total := joint_total _ _ _
  support := by
    intro x y h
    obtain ⟨z, rfl, rfl⟩ := joint_pos h
    rw [state_change]
    exact hδ z.1
  bound := by
    rw [joint_flip, two_mul]
    exact add_le_add (insertion_moment hminus _) (insertion_moment hplus _)

variable [DecidableEq G]

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [NeZero k] in
lemma stateSum_mem (v : α → G) (u : β → G) (A : Finset G)
    (hv : ∀ a, v a ∈ A) (hu : ∀ b, u b ∈ A) (z : State k α β) :
    stateSum v u z ∈ 2 • (k • A) := by
  rw [two_nsmul]
  apply add_mem_add
  · exact mem_nsmul.mpr ⟨(fun i => ⟨v (z.1 i), hv _⟩), by rw [List.sum_ofFn]⟩
  · exact mem_nsmul.mpr ⟨(fun i => ⟨u (z.2 i), hu _⟩), by rw [List.sum_ofFn]⟩

/-- A common finite carrier W suffices for arbitrary finite collections
of representations. The law and both pairs of letters may depend on δ. -/
def CanInsert (W : Type*) [Fintype W] (p : Law α) (q : Law β)
    (v : α → G) (u : β → G) (k : ℕ) (C : ℝ) (F : Finset G) (δ : G) : Prop :=
  ∃ (P : Law W) (a c : W → α) (b d : W → β),
    Spread P p q a b k C ∧ Spread P p q c d k C ∧
    ∀ w, δ - (v (c w) + u (d w) - (v (a w) + u (b w))) ∈ F

omit [DecidableEq G] in
lemma CanInsert.gives {p : Law α} {q : Law β} {v : α → G} {u : β → G}
    {C : ℝ} {F : Finset G} {δ : G} (h : CanInsert W p q v u k C F δ) :
    Nonempty (Insertion (slots k p q) (stateSum v u) (↑F) δ (2 * (1+3*C))) := by
  obtain ⟨P, a, c, b, d, hm, hp, he⟩ := h
  exact ⟨pairedInsertion v u _ _ hm hp he⟩

theorem two_lists {ω : G → Type*} [∀ δ, Fintype (ω δ)]
    (p : Law α) (q : Law β) (v : α → G) (u : β → G)
    (A D F : Finset G) (N l : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hA : 0 ∈ A) (hD : D ⊆ A - A) (hv : ∀ x, v x ∈ A) (hu : ∀ y, u y ∈ A)
    (hF : 0 ∈ F) (hsym : ∀ f ∈ F, -f ∈ F)
    (ins : ∀ δ ∈ D, δ ≠ 0 → CanInsert (ω δ) p q v u k C F δ ∨
      CanInsert (ω δ) p q v u k C F (-δ))
    (hl : (1 - 1 / (2 * (2 * (1 + 3*C))))^l * N ≤ k) :
    ∃ Z : Finset G, N • D ⊆ Z + (l * 2^l * N) • F ∧
      Z.card ≤ (k • A).card ^ ((2 * l + 2) * (l+1)) := by
  obtain ⟨Z, hZ, hc⟩ := cover (slots k p q) (stateSum v u) A D F (2 • (k • A)) (2 * (1 + 3*C))
    (by linarith) hA hD (stateSum_mem v u A hv hu) hF hsym
    (fun δ hd hn => (ins δ hd hn).imp CanInsert.gives CanInsert.gives) N k l hl
  refine ⟨Z, hZ, hc.trans ?_⟩
  have h : (2 • (k • A)).card ^ (l * (l+1)) ≤ ((k • A).card ^ 2) ^ (l * (l+1)) :=
    Nat.pow_le_pow_left card_nsmul_le _
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← pow_mul, ← pow_add]
  exact le_of_eq (congrArg ((k • A).card ^ ·) (by ring))

end

end Green27.Walk

