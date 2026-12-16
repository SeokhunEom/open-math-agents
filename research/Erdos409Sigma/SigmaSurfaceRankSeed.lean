import SigmaSurfaceRankIndependent

/-! The constant and the two independent base coordinates start the construction. -/

namespace SigmaSurfaceRank
noncomputable section
open Filter Finset Module
open scoped Classical
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaProjection (tuple)
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : Bool → L} {m : ℕ}
variable {f : Fin m → L} {S : Set L}

lemma seed [CharZero L] (s : AlgebraicIndependent K x) :
    LinearIndependent K (tuple (fun _ : Fin 1 => (1:L)) x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro b e i
  rw [Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_bool] at e
  let a := algebraMap K L
  simp only [Algebra.smul_def] at e
  change a (b (.inl default))*1+
    (a (b (.inr true))*x true+a (b (.inr false))*x false)=0 at e
  have t (j : Bool) : b (.inr j)=0 := by
    obtain ⟨D,h⟩ := algebraicIndependent_iff_deriv.mp s (fun i => if i=j then 1 else 0)
    apply a.injective
    have d := congrArg D e
    cases j <;> simpa [a,Derivation.leibniz,h] using d
  rcases i with i|j
  · fin_cases i
    apply a.injective
    simpa [t] using e
  exact t j

def insertIndex : Fin (m+1) ⊕ Bool → Option (Fin m ⊕ Bool) :=
  Sum.elim (Fin.cases none (fun i => some (.inl i))) (fun i => some (.inr i))

lemma insert_inj : Function.Injective (insertIndex (m:=m)) := by
  rintro (i|b) (j|c)
  · cases i using Fin.cases <;> cases j using Fin.cases <;> simp [insertIndex]
  · cases i using Fin.cases <;> simp [insertIndex]
  · cases j using Fin.cases <;> simp [insertIndex]
  simp [insertIndex]

lemma augment {z : L} (s : LinearIndependent K (tuple f x))
    (e : z∉Submodule.span K (Set.range (tuple f x))) :
    LinearIndependent K (tuple (Fin.cons z f) x) := by
  convert! (s.option e).comp insertIndex insert_inj using 1
  funext j
  rcases j with i|b
  · cases i using Fin.cases <;> simp [insertIndex,tuple]
  rfl

#print axioms seed
#print axioms insert_inj
#print axioms augment
end
end SigmaSurfaceRank
