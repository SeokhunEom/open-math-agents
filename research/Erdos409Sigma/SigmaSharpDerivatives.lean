import SigmaSharpNonzero
import SigmaSharpField

/-! The two partials preserve any intermediate field between the coordinate field and its relative algebraic closure. -/

namespace SigmaSharp
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaDouble
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}
variable {m n : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}

lemma under (g : variableAt u a∈G) (h : variableAt u q∈G) :
    Surface l (pair u a q)≤G := by
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  cases i
  · exact h
  exact g

lemma output (e : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (ha : variableAt u a∈G) (hq : variableAt u q∈G) (hr : variableAt u r∈G) :
    variableAt u b∈G := by
  have h := SigmaBracketBound.step e
  have n : variableAt u r≠0 := mk_ne_zero.mpr
    (e.mono fun _ t => Nat.cast_ne_zero.mpr t.dst.qp.pos.ne')
  rw [(eq_div_iff (pow_ne_zero 2 n)).mpr (eq_sub_of_add_eq h)]
  exact div_mem (sub_mem (mul_mem (add_mem ha (one_mem _))
    (add_mem (add_mem (pow_mem hq _) hq) (one_mem _))) (one_mem _)) (pow_mem hr _)

lemma derivatives (ax : axes P Q (pair u a q))
    (g : variableAt u a∈G) (h : variableAt u q∈G)
    (d : W∈belongs l a q) (m : W∈G) : P W∈G ∧ Q W∈G := by
  have s := under g h
  have u (x : Bool) : P (pair _ a q x)∈G ∧ Q (pair _ a q x)∈G := by
    cases x
    · rw [ax.2.1,ax.2.2.2]
      exact ⟨zero_mem _,one_mem _⟩
    rw [ax.1,ax.2.2.1]
    exact ⟨one_mem _,zero_mem _⟩
  exact ⟨preserve s (fun _ t => adjoin_values s (by rintro _ ⟨i,rfl⟩;exact (u i).1) t) m
    (mem_acl.mp d),preserve s (fun _ t => adjoin_values s
      (by rintro _ ⟨i,rfl⟩;exact (u i).2) t) m (mem_acl.mp d)⟩

#print axioms output
#print axioms derivatives
end
end SigmaSharp
