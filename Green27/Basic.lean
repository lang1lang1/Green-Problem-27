import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Abel

open scoped Pointwise

namespace Green27

variable {G : Type*} [AddCommGroup G]

/-- Every sum admits a second unordered pair, including diagonal sums. -/
def NoUniqueSums (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

/-- The three summands are not all equal to the input. -/
def Ternary (C : Finset G) : Prop :=
  ∀ x ∈ C, ∃ u ∈ C, ∃ v ∈ C, ∃ w ∈ C,
    x + x + x = u + v + w ∧ ¬ (u = x ∧ v = x ∧ w = x)

variable [DecidableEq G] {C : Finset G}

/-- Among the three pairings of four summands, only a repeated triple
can prevent one of the other two pairings from giving a new pair. -/
theorem pairing_transfer
    (h : ∀ x ∈ C, ∀ y ∈ C, ∃ u ∈ C, ∃ v ∈ C, ∃ w ∈ C,
      x+x+x = u+v+w ∧ u ≠ x ∧ u+y ≠ x+x) :
    NoUniqueSums (C+C) := by
  intro s hs t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp ht
  by_cases h₁ : (a+b = a+c ∧ c+d = b+d) ∨ (a+b = b+d ∧ c+d = a+c)
  case neg => exact ⟨a+c, Finset.add_mem_add ha hc, b+d, Finset.add_mem_add hb hd, by abel, h₁⟩
  by_cases h₂ : (a+b = a+d ∧ c+d = b+c) ∨ (a+b = b+c ∧ c+d = a+d)
  case neg => exact ⟨a+d, Finset.add_mem_add ha hd, b+c, Finset.add_mem_add hb hc, by abel, h₂⟩
  have p : b = c ∨ a = d := h₁.imp (fun e => add_left_cancel e.1)
    (fun e => add_right_cancel (e.1.trans (add_comm b d)))
  have q : b = d ∨ a = c := h₂.imp (fun e => add_left_cancel e.1)
    (fun e => add_right_cancel (e.1.trans (add_comm b c)))
  have tr : ∃ x ∈ C, ∃ y ∈ C, (a+b = x+x ∧ c+d = x+y) ∨ (a+b = x+y ∧ c+d = x+x) := by
    rcases p with hbc | had <;> rcases q with hbd | hac
    · exact ⟨b,hb,a,ha,Or.inr ⟨add_comm _ _, by rw [← hbc, ← hbd]⟩⟩
    · exact ⟨c,hc,d,hd,Or.inl ⟨by rw [hac,hbc],rfl⟩⟩
    · exact ⟨d,hd,c,hc,Or.inl ⟨by rw [had,hbd],add_comm _ _⟩⟩
    · exact ⟨a,ha,b,hb,Or.inr ⟨rfl,by rw [← had, ← hac]⟩⟩
  obtain ⟨x,hx,y,hy,e⟩ := tr
  obtain ⟨u,hu,v,hv,w,hw,he,hu₁,hu₂⟩ := h x hx y hy
  have hux : u + y ≠ x + y := fun eq => hu₁ (add_right_cancel eq)
  have sum : x+x+(x+y) = u+y+(v+w) := by
    rw [← add_assoc, he]
    abel
  refine ⟨u+y, Finset.add_mem_add hu hy, v+w, Finset.add_mem_add hv hw, ?_, ?_⟩
  · rcases e with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · rw [e₁,e₂]; exact sum
    · rw [e₁,e₂,add_comm]; exact sum
  · rcases e with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;> rw [e₁,e₂] <;>
      rintro (⟨h₃,_⟩ | ⟨_,h₃⟩)
    · exact hu₂ h₃.symm
    · exact hux h₃.symm
    · exact hux h₃.symm
    · exact hu₂ h₃.symm

theorem balanced_add_self
    (h : ∀ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x+x=y+z ∧ y≠x ∧ y≠z) :
    NoUniqueSums (C+C) := by
  apply pairing_transfer
  intro x hx y _
  obtain ⟨u, hu, v, hv, e, hux, huv⟩ := h x hx
  by_cases hy : u+y=x+x
  · have hvx : v ≠ x := by
      intro h'
      rw [h'] at e
      exact hux (add_right_cancel e.symm)
    refine ⟨v,hv,u,hu,x,hx,by rw [e,add_comm v u],hvx,?_⟩
    exact fun eq => huv (add_right_cancel (hy.trans eq.symm))
  · exact ⟨u,hu,v,hv,x,hx,by rw [e],hux,hy⟩

theorem balanced_add_self_odd (h2 : ∀ x y : G, x + x = y + y → x = y)
    (h : ∀ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x+x=y+z ∧ y≠x) :
    NoUniqueSums (C+C) := by
  apply balanced_add_self
  intro x hx
  obtain ⟨y,hy,z,hz,e,ne⟩ := h x hx
  refine ⟨y,hy,z,hz,e,ne,?_⟩
  rintro rfl
  exact ne (h2 x y e).symm

end Green27
