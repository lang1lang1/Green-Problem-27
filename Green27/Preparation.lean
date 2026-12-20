import Green27.Basic
import Green27.Rectangle
import Green27.Frequency
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Rows between active blocks, with multiplicity at most four after
passing to ordered inputs. -/
open Finset
open scoped Pointwise
noncomputable section
namespace Green27.Preparation
open Walk

private theorem rotate {α β : Type*} [Fintype α] (f : α → β) :
    ∃ π : Equiv.Perm α, (∀ a, f (π a) = f a) ∧
      ∀ a b, π a = a → f a = f b → a = b := by
  classical
  let T (y : β) := {x // f x = y}
  let e (y : β) := Fintype.equivFin (T y)
  let δ (y : β) : Equiv.Perm (T y) :=
    (e y).trans ((finRotate _).trans (e y).symm)
  refine ⟨Equiv.ofFiberEquiv δ,Equiv.ofFiberEquiv_map δ,?_⟩
  intro a b ha hab
  let u : T (f a) := ⟨a,rfl⟩
  let v : T (f a) := ⟨b,hab.symm⟩
  have hu : δ (f a) u = u := Subtype.ext ha
  have h := congrArg (e (f a)) hu
  simp only [δ,Equiv.trans_apply,Equiv.apply_symm_apply,finRotate_apply] at h
  have : NeZero (Fintype.card (T (f a))) := ⟨(Fintype.card_pos_iff.mpr ⟨u⟩).ne'⟩
  have h1 : (1 : Fin (Fintype.card (T (f a)))) = 0 := by
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hn := Fin.one_eq_zero_iff.mp h1
  have hs : Subsingleton (T (f a)) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact congrArg Subtype.val (hs.elim u v)

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {L : Type*} [DecidableEq L]

/-- The repeated outputs are replaced by the next input in their fiber.
Singleton fibers keep their old outputs. -/
theorem cap_rows {α β : Type*} [Fintype α] (g : α → β) (hg : Function.Injective g)
    (w : β → G) (R : Finset G) (h0 : 0 ∈ R) (hr : -R = R)
    (h : ∀ a : α, ∃ z, z ≠ g a ∧ w (g a) - w z ∈ R) :
    ∃ (o : α → β) (color : α → Bool),
      (∀ a, o a ≠ g a ∧ w (g a) - w (o a) ∈ R+R) ∧
      ∀ a b, o a = o b → color a = color b → a = b := by
  classical
  choose f hf he using h
  obtain ⟨π,hπ,hfix⟩ := rotate f
  let o a := if π a = a then f a else g (π a)
  refine ⟨o,fun a => decide (π a = a),?_,?_⟩
  · intro a
    unfold o
    split
    · exact ⟨hf a,by simpa using add_mem_add (he a) h0⟩
    · rename_i hn
      refine ⟨fun e => hn (hg e),?_⟩
      have hm := neg_mem_neg (he (π a))
      rw [hr,hπ] at hm
      convert add_mem_add (he a) hm using 1
      abel
  · intro a b ho hc
    simp only [decide_eq_decide] at hc
    unfold o at ho
    by_cases ha : π a = a
    · rw [ite_eq_left ha,ite_eq_left (hc.mp ha)] at ho
      exact hfix _ _ ha ho
    · rw [ite_eq_right ha,ite_eq_right (mt hc.mpr ha)] at ho
      exact π.injective (hg ho)

def value (x : L → G) : Sym2 L → G :=
  Sym2.lift ⟨fun i j => x i + x j,fun _ _ => add_comm _ _⟩

def inputs (I : Finset L) := I.offDiag.image (fun p => s(p.1,p.2))

variable [Finite G]

/-- The cross-sum bound supplies one row for each unordered input. -/
theorem initial_rows {k : ℕ} (I : Finset L) (x : L → G) (B : L → Finset G)
    (A R : Finset G) (ha : NoUniqueSums A) (hr : -R = R)
    (hb : ∀ i ∈ I, (B i).Nonempty ∧ (B i).card < k)
    (hsub : ∀ i, B i ⊆ A) (hcov : ∀ a ∈ A, ∃ i, a ∈ B i)
    (hoff : ∀ i, ∀ a ∈ B i, a - x i ∈ R)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac) :
    ∀ p : inputs I, ∃ z : Sym2 L, z ≠ p.val ∧ value x p.val - value x z ∈ 4 • R := by
  rintro ⟨p,hp'⟩
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hp'
  obtain ⟨hi,hj,_⟩ := mem_offDiag.mp hij
  obtain ⟨a,ha',b,hb',hleave⟩ := Rectangle.exit_pair (B i) (B j) (hb i hi).1 (hb j hj).1
    (hb i hi).2 (hb j hj).2 hp
  obtain ⟨c,hc,d,hd,he,hn⟩ := ha a (hsub i ha') b (hsub j hb')
  obtain ⟨u,hu⟩ := hcov c hc
  obtain ⟨v,hv⟩ := hcov d hd
  refine ⟨s(u,v),?_,?_⟩
  · intro e
    apply hleave c d he hn
    change s(u,v) = s(i,j) at e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨hu,hv⟩
    · exact .inr ⟨hv,hu⟩
  · change x i + x j - (x u + x v) ∈ 4 • R
    have hm := add_mem_add (add_mem_add (neg_mem_neg (hoff i a ha')) (neg_mem_neg (hoff j b hb')))
      (add_mem_add (hoff u c hu) (hoff v d hv))
    rw [hr] at hm
    rw [show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul]
    convert hm using 1
    calc
      _ = x i + x j - (x u + x v) - (a+b) + (c+d) := by rw [he]; abel
      _ = _ := by abel

def preimages (I : Finset L) (T : Table L) (z : Sym2 L) :=
  I.offDiag.filter (fun p => s(T p.1 p.2 true,T p.1 p.2 false) = z)

omit [Finite G] in
lemma local_of_global {I : Finset L} {T : Table L} {i : L}
    (h : ∀ z, (preimages I T z).card ≤ 4) (hi : i ∈ I) (u v : L) :
    (pairRows I T i u v).card ≤ 4 := by
  refine le_trans ?_ (h s(u,v))
  apply card_le_card_of_injOn (fun j => (i,j))
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hi,hj,hne.symm⟩,
      Sym2.eq_iff.mpr (he.imp_right fun e => e.symm)⟩
  · exact fun _ _ _ _ e => (Prod.mk.inj e).2

omit [Finite G] in
private lemma four_preimages (I : Finset L) (T : Table L)
    (c : L × L → Bool)
    (hc : ∀ p ∈ I.offDiag, ∀ q ∈ I.offDiag, c p = c q →
      s(T p.1 p.2 true,T p.1 p.2 false) = s(T q.1 q.2 true,T q.1 q.2 false) →
        s(p.1,p.2) = s(q.1,q.2)) (z : Sym2 L) : (preimages I T z).card ≤ 4 := by
  have h : (preimages I T z).card ≤ 2 * (univ : Finset Bool).card := by
    apply card_le_mul_card_image_of_maps_to (fun p _ => mem_univ (c p))
    intro b _
    let S := (preimages I T z).filter (fun p => c p = b)
    rcases S.eq_empty_or_nonempty with he|⟨p,hp⟩
    · change S.card ≤ 2
      simp [he]
    refine le_trans (card_le_card ?_) (card_le_two (a:=p) (b:=p.swap))
    intro q hq
    obtain ⟨hp,hpb⟩ := mem_filter.mp hp
    obtain ⟨hq,hqb⟩ := mem_filter.mp hq
    obtain ⟨hp,hpz⟩ := mem_filter.mp hp
    obtain ⟨hq,hqz⟩ := mem_filter.mp hq
    rw [mem_insert,mem_singleton]
    exact Sym2.mk_eq_mk_iff.mp (hc _ hq _ hp (hqb.trans hpb.symm) (hqz.trans hpz.symm))
  simpa using h

/-- Construct the table used for the cancellation and high-degree steps.
No disjointness assumption is needed for the initial row selection. -/
theorem make_table {k : ℕ} (I : Finset L) (x : L → G) (B : L → Finset G)
    (A R : Finset G) (ha : NoUniqueSums A) (hr : -R = R) (h0 : 0 ∈ R)
    (hb : ∀ i ∈ I, (B i).Nonempty ∧ (B i).card < k)
    (hsub : ∀ i, B i ⊆ A) (hcov : ∀ a ∈ A, ∃ i, a ∈ B i)
    (hoff : ∀ i, ∀ a ∈ B i, a - x i ∈ R)
    (hp : 4 * (k:ℝ) < Real.log (Nat.card G).minFac) :
    ∃ T : Table L, TableBounds I x T (8 • R) ∧
      (∀ z, (preimages I T z).card ≤ 4) ∧
      ∀ i ∈ I, ∀ j ∈ I.erase i, s(T i j true,T i j false) ≠ s(i,j) := by
  obtain ⟨o,c,he,hinj⟩ := cap_rows (fun p : inputs I => p.val) Subtype.val_injective (value x)
    (4 • R) (zero_mem_nsmul h0) (by rw [← neg_nsmul,hr])
    (initial_rows I x B A R ha hr hb hsub hcov hoff hp)
  let out (i j : L) := if h : s(i,j) ∈ inputs I then o ⟨_,h⟩ else s(i,j)
  let col (p : L × L) := if h : s(p.1,p.2) ∈ inputs I then c ⟨_,h⟩ else false
  let T : Table L := fun i j b => if b then (out i j).out.1 else (out i j).out.2
  have hT (i j : L) : s(T i j true,T i j false) = out i j := by
    simpa [T] using Sym2.mk_fst_out_snd_out (out i j)
  have hin (p : L × L) (h : p ∈ I.offDiag) : s(p.1,p.2) ∈ inputs I :=
    mem_image_of_mem (fun q => s(q.1,q.2)) h
  have hpair (i : L) (hi : i ∈ I) (j : L) (hj : j ∈ I.erase i) : s(i,j) ∈ inputs I :=
    hin (i,j) (mem_offDiag.mpr ⟨hi,(mem_erase.mp hj).2,(mem_erase.mp hj).1.symm⟩)
  have hcard : ∀ z, (preimages I T z).card ≤ 4 := by
    apply four_preimages I T col
    intro p hp q hq hc ht
    rw [hT,hT] at ht
    simp only [out,col,dite_eq_left (hin p hp),dite_eq_left (hin q hq)] at ht hc
    exact congrArg Subtype.val (hinj _ _ ht hc)
  refine ⟨T,⟨?_,fun _ hi => local_of_global hcard hi⟩,hcard,?_⟩
  · intro i hi j hj
    change value x s(i,j) - value x s(T i j true,T i j false) ∈ 8 • R
    rw [hT,show (8:ℕ) = 4+4 by decide,add_nsmul]
    simp only [out,dite_eq_left (hpair i hi j hj)]
    exact (he ⟨_,hpair i hi j hj⟩).2
  · intro i hi j hj
    rw [hT]
    simp only [out,dite_eq_left (hpair i hi j hj)]
    exact (he ⟨_,hpair i hi j hj⟩).1

end Green27.Preparation
