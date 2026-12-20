import SigmaHarborSeed

/-! The finite set of extra parameters may be chosen among the observations themselves. -/

namespace SigmaHarbor
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable  {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {f : I → U u} {p : I → ℝ}
variable {C B : ℝ} {S : Set (U u)}
open SigmaLookup (Short lookup)
open SigmaTri (cl)
variable {L : ℕ → ℕ} {T : Set (U u)} {m : ℕ} {d : I → U u} {h : I → ℝ}

open KaehlerDifferential

lemma finite_over {W : Set (U u)} (t : T.Finite)
    (h : W⊆((adjoin E T).acl : Set (U u))) :
    ∃ R : Set (U u),R.Finite ∧ R⊆W ∧ W⊆((adjoin E R).acl : Set (U u)) := by
  obtain ⟨R,g,a,b⟩ := exists_basis_subset E W
  let V := dSpan E T
  have : FiniteDimensional (U u) V := Module.Finite.span_of_finite _ (t.image _)
  have y (i : R) : D E (U u) i.val∈V := mem_dSpan.mpr (h (g i.property))
  let f : R → V := fun i => ⟨_,y i⟩
  have e : LinearIndependent (U u) f :=
    LinearIndependent.of_comp V.subtype (ai_iff_li_differential.mp a)
  exact ⟨R,e.finite,g,b⟩

lemma prune {W : Set (U u)} (t : T.Finite) (h : W⊆(cl (S ∪ T) : Set (U u))) :
    ∃ R : Set (U u),R.Finite ∧ R⊆W ∧ W⊆(cl (S ∪ R) : Set (U u)) := by
  let F := adjoin ℚ S
  have e (V : Set (U u)) : cl (S ∪ V)=(F.adjoinSet V).acl := by
    rw [adjoinSet_eq,←adjoin_union]
  rw [e] at h
  obtain ⟨R,d,g,b⟩ := finite_over (E:=F) t (W:=W) (fun _ k =>
    mem_acl.mpr (mem_acl.mp (h k)))
  refine ⟨R,d,g,?_⟩
  rw [e]
  exact fun _ k => mem_acl.mpr (mem_acl.mp (b k))

#print axioms finite_over
#print axioms prune
end
end SigmaHarbor
