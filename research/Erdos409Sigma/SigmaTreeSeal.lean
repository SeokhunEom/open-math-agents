import SigmaTreeBranch

/-! Remove the stopping length by choosing a compatible representative in each dyadic class. -/

namespace SigmaTree
noncomputable section
open Filter Finset SigmaProbes SigmaMinor SigmaIndex
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]

def Link (M : Model I) (D : ℕ → Duo I) (n : ℕ) (E : ℕ → Duo I) (m : ℕ) :=
  M.score D n=M.score E m ∧ Same D E (min n m)

lemma Link.symm (h : Link M D n E m) : Link M E m D n :=
  ⟨h.1.symm,by rw [min_comm];exact h.2.symm⟩

theorem Link.trans (v : Path M D n) (w : Path M F j)
    (p : Link M D n E m) (q : Link M E m F j) : Link M D n F j := by
  refine ⟨p.1.trans q.1,?_⟩
  by_cases s : min n j ≤ m
  · exact (p.2.shrink (by omega)).trans (q.2.shrink (by omega))
  have a : Same D E m := p.2.shrink (by omega)
  have b : Same E F m := q.2.shrink (by omega)
  apply v.agree w (a.trans b) (by omega) _ (min_le_left _ _) (min_le_right _ _)
  rw [p.1,Model.score,Model.score,a.weight M]

def Pool (M : Model I) (D : ℕ → Duo I) (n i : ℕ) (a : Duo I) :=
  ∃ E m,Path M E m ∧ Link M D n E m ∧ i< m ∧ a=E i

def select (P : Duo I → Prop) := if h : ∃ a,P a then h.choose else 0

def recordRow (M : Model I) (D : ℕ → Duo I) (n i : ℕ) := select (Pool M D n i)

theorem recordRowed (h : Path M D n) (v : i< n) : recordRow M D n i=D i := by
  have a : ∃ e,Pool M D n i e := ⟨_,D,n,h,⟨rfl,by rw [min_self];exact Same.refl _ _⟩,v,rfl⟩
  rw [recordRow,select,dite_eq_left a]
  obtain ⟨E,m,_,p,b,z⟩ := a.choose_spec
  exact z.trans (p.2 i (lt_min v b)).symm

theorem Link.recordRow_eq (v : Path M D n) (w : Path M E m)
    (p : Link M D n E m) : recordRow M D n=recordRow M E m := by
  funext i
  unfold recordRow
  apply congrArg select
  ext a
  constructor
  · rintro ⟨F,j,g,q,b,r⟩
    exact ⟨F,j,g,p.symm.trans w g q,b,r⟩
  rintro ⟨F,j,g,q,b,r⟩
  exact ⟨F,j,g,p.trans v g q,b,r⟩

#print axioms Link.symm
#print axioms Link.trans
#print axioms recordRowed
#print axioms Link.recordRow_eq
end
end SigmaTree
