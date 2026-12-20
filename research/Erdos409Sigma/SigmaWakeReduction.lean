import SigmaWakeTransition

/-! The contribution from a vanishing output derivative comes from a unit chart. -/

namespace SigmaWake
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
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes mapped_scalar)
open SigmaPitch (Pays)
open Polynomial
variable {P : ℚ[X]} {R K : Type} [Field R] [CharZero R] [CommRing K] [Algebra ℚ K]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {T A W : K}
variable {H : IntermediateField ℚ (U u)} {s : U u}
variable (g : Transition u M w k P q a y b)
include g

lemma Transition.exceptional (l : Tendsto M u atTop)
    (a₀ : N u a∈H) (q₀ : N u q∈H)
    (f : D (N u a*N u q^k)=0) (z : D (N u q)=N u q) (m : D (N u a)=-(k:U u)*N u a)
    (e : Vanishes u y (D (N u b*N u y^2))) :
    ∃ v∈H,invertible u y v ∧ ld D v∉place u y := by
  let L := inputs u q a
  let σ := L.val
  have h : ∀ v : L,σ v∈place u y :=
    consists (nat_place ..) (nat_place ..) (mapped_scalar g.py (g.to_top l))
  obtain ⟨R,_,alg,_,φ,w⟩ := SigmaEcho.residue (F:=ℚ) g.py σ.toRingHom h
  have unique : alg=DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  let T : L := ⟨N u q,Algebra.subset_adjoin (by simp)⟩
  let A : L := ⟨N u a,Algebra.subset_adjoin (by simp)⟩
  have j : φ T≠0 ∨ φ A≠0 := by
    simp only [ne_eq,w]
    exact survive g.py g.cop
  have d : ∀ v : L,σ v∈H := consists q₀ a₀ (fun _ => SubfieldClass.ratCast_mem _ _)
  have o := SigmaEcho.zero_at g.py g.eq
  rw [←g.eq] at e
  exact fiber (σ:=σ) (φ:=φ) (T:=T) (A:=A) g.py (g.to_top l) w d (g.height l)
    j g.power g.good (g.large l) f z m o e

#print axioms Transition.exceptional
end
end SigmaWake
