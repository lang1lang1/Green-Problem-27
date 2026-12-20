import Green27.GroupingParts
import Green27.ExternalSource
import Green27.Parameters

/-! Input to the elimination stages. All branches share the same alphabet
and frame interface. -/

open Finset Real
open scoped Pointwise
noncomputable section

namespace Green27.Grouping
open Green27.Walk Green27.Preparation Green27.Elimination

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
  {d : First A} {t J : ℕ}

def early (d : First A) := 8 • errors d.p.P d.p.r

lemma early_zero (d : First A) : 0 ∈ early d :=
  zero_mem_nsmul (errors_zero d.p.zero _)

lemma early_neg (d : First A) : -early d = early d := by
  rw [early,← neg_nsmul,errors_symm]

/-- Here X is unsigned. The external alphabet consists of zero and
both signs of the elements of X. -/
inductive StageSource (d : First A) (t J : ℕ) (X : Finset G) : Prop where
  | empty (h : X = ∅)
  | direct (U V : Finset G) (hu : X = U ∪ V)
      (h : ∀ N c : ℕ, N ≤ c*(2^J)^c*t →
        DirectBound A U (early d + higher (Ico J (topLevel A.card t)) (original d t) J) t J N c ∧
        DirectBound A V (early d + higher (Ico J (topLevel A.card t)) (original d t) J) t J N c)
  | dense (R : Finset d.p.S) (hr : R ⊆ d.I) (hne : roundCut A.card < R.card)
      (hx : X = R.image Subtype.val) (Δ : ℝ) (hp : 0 < Δ)
      (h : DenseRows d.I R d.T (K A.card) t (2^J) Δ)
  | pool (R U : Finset d.p.S) (hr : R ⊆ d.I) (hne : roundCut A.card < R.card)
      (hx : X = R.image Subtype.val) (hu : U ⊆ d.I \ R)
      (hM : Fintype.card d.p.S ≤ 3*d.I.card)
      (rows : ∀ i ∈ R, ∃ T ⊆ U, d.I.card ≤ 250*T.card ∧
        Usable d.I d.T (((2^J:ℕ):ℝ) * density (K A.card) t) i T)
      (cost : ∀ v : ℕ, E (U.image Subtype.val) v ≤
        (2*(Regime.denominator A.card)^2:ℕ) *
          log ((2*(Regime.denominator A.card)^2+2*v+1:ℕ):ℝ) + E (early d) v +
        ∑ j ∈ Ico J (topLevel A.card t), E (original d t j) (8*v))

def alphabet (d : First A) (t J : ℕ) (B : ℕ → Finset G) (X T : Finset G)
    (hz : ∀ j, 0 ∈ B j) (ht : 0 ∈ T) : Alphabet G where
  P := early d + T
  X := signed X
  s := Ico J (topLevel A.card t)
  F := original d t
  B := B
  hp := by simpa using add_mem_add (early_zero d) ht
  hx := mem_insert_self _ _
  hf _ _ := mem_insert_self _ _
  hb j _ := hz j

structure Stage (d : First A) (t J : ℕ) where
  start : Frame G
  O : Finset G
  F : ℕ → Finset G
  M : Finset G
  X : Finset G
  B : ℕ → Finset G
  zero : ∀ j, 0 ∈ B j
  sub : O ⊆ A
  ordinary : ∀ y ∈ O, start.q y = start.x y ∧ start.tag y = topLevel A.card t
  outside : ∀ y ∈ A \ O, start.x y = y ∧ start.tag y ≤ topLevel A.card t ∧
    start.q y ∈ F (start.tag y)
  external : F 0 ⊆ {0}
  exceptional : (O.image start.x).card ≤ 3*roundCut A.card
  counts : ∀ j, ((F (j+1)).card:ℝ) ≤ 8081*cutoff (density (K A.card) t) j
  marked : M ⊆ A
  budget : (M.card:ℝ) ≤ (A.card:ℝ)^(0.49:ℝ)
  pool : Finset d.p.S
  pool_ne : pool.Nonempty
  size : ℕ
  size_pos : 0 < size
  pool_le : pool.card ≤ 3*size
  mixed : ∀ j ∈ Ico J (topLevel A.card t), ∀ w ∈ B j, w ≠ 0 →
    ∃ (i y : d.p.S) (q : ℕ) (U V : Finset d.p.S) (f : d.p.S → d.p.S) (e : d.p.S → pool),
      (w = i.val - y.val ∨ -w = i.val - y.val) ∧
      Oriented d.I d.T i V f (fun l => (e l).val) ∧ (∀ l ∈ V, f l ∈ U) ∧
      (∀ l ∈ U, l.val - y.val ∈ higher (Ico J (topLevel A.card t)) (original d t) j) ∧
      2^j ≤ q ∧ U.card*q^3 ≤ 2*t ∧ Fintype.card d.p.S*q^3 ≤ 3*(t*size) ∧
      size*2^j ≤ V.card*q^3
  source : StageSource d t J X
  frozen : ∀ T : Finset G, ∀ hz : 0 ∈ T, signed M ⊆ T →
    Frozen (alphabet d t J B X T zero hz) (start.state A).stored 13 64
  offsets : ∀ T : Finset G, 0 ∈ T → (start.state A).ordinary ⊆ 13 • (early d + T)

def Stage.alpha (a : Stage d t J) (T : Finset G) (hz : 0 ∈ T) :=
  alphabet d t J a.B a.X T a.zero hz

lemma DirectBound.mono {X O O' : Finset G} {N c : ℕ}
    (h : DirectBound A X O t J N c) (ho : O ⊆ O') :
    DirectBound A X O' t J N c := by
  obtain ⟨Z,l,hz,hc,hl⟩ := h
  exact ⟨Z,l,hz.trans (add_subset_add (Subset.refl Z) (nsmul_subset_nsmul_left ho)),hc,hl⟩

theorem direct_source {U V X R : Finset G} {a : Alphabet G} {c r b e : ℕ} {C : ℝ}
    (hx : a.X = signed X) (hs : a.s = Ico J (topLevel A.card t)) (hf : a.F = original d t)
    (hu : X = U ∪ V)
    (h : ∀ N c : ℕ, N ≤ c*(2^J)^c*t →
      DirectBound A U (early d + higher (Ico J (topLevel A.card t)) (original d t) J) t J N c ∧
      DirectBound A V (early d + higher (Ico J (topLevel A.card t)) (original d t) J) t J N c)
    (hr : early d ⊆ R) (hn : r*t ≤ c*(2^J)^c*t) (hw : 2*directCost c * psi J ≤ 1/4)
    (hlen : 2*((2^J)^directDegree c*t) + r*t ≤ errorLength a.s b t)
    (he : 8*((2^J)^directDegree c*t) ≤ e) :
    ExternalSource A R a t J b r e C := by
  have hzero := hr (early_zero d)
  obtain ⟨h₁,h₂⟩ := h _ _ hn
  have hle : early d + higher (Ico J (topLevel A.card t)) (original d t) J ⊆
      R + higher a.s a.F J := by rw [hs,hf]; exact add_subset_add hr (Subset.refl _)
  exact .direct U V X c hx (by rw [hu]; exact subset_add_left _ hzero)
    (h₁.mono hle) (h₂.mono hle) hw hlen he

end Green27.Grouping
