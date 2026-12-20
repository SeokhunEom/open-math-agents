import SigmaResidue3Avoid
import SigmaTripleStepPair

/-! An independent pair rules out a table-valued next base. -/

namespace SigmaTripleStep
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaVolume3 (field cube Good Dual Works Rule plot dets)
open SigmaThreeMin (Step)
open SigmaLocal3 (Valid Mode input stage slope price gross score)
open SigmaCorrespondence (phi)
open SigmaBorder (High Scale Order)
open SigmaPlace (prime_nz)
open SigmaExcess (den_eq)
variable {a q r b z c t : ℕ → ℕ} {D : Fin 3 → Partial l} {X : Fin 3 → U u}
variable {x y w Y : U u} {k K : ℕ} {ε α β γ : ℝ}
open SigmaTables (atIndex record)
open SigmaSieve (Chain)
open SigmaCofactor (shift start forward)
open SigmaJac3 (triple Context bracket ok ahead)
variable {A R : ℕ → ℕ → ℕ} {m j : ℕ}


open SigmaGenericPair (pair)
open SigmaSharp (belongs)


theorem fresh (s : ∀ᶠ i in u,Chain (N i) 2 (A i) (R i))
    (d : Broad u N (start R A 0)) (h : Limited u N A R 0)
    (h' : Limited u N A R 1)
    (g : AlgebraicIndependent (constants l) (pair u (atIndex A 0) (atIndex R 0))) :
    ¬Small u N plain (atIndex R 1) := by
  intro v
  have e := transition s (by decide : 0<2)
  have p := SigmaTables.read_base e l v
  have k := dependent g (fixed s d h p)
  obtain ⟨P,Q,j,_⟩ := SigmaTables.axes_exist g
  have t : SigmaBorder.Extension (atIndex A 0) (atIndex R 0) (atIndex R 1)
      (atIndex A 1) (atIndex R 2) (atIndex A 2) P Q :=
    ⟨⟨e,SigmaSharp.pair_broad d,base_full g e,j,h',SigmaPlace.const_inside p⟩,
      transition s (by decide : 1<2),mod3 s (by decide),k⟩
  apply t.transverse
  have x : P (variableAt u (atIndex R 1))=0 := P.map_algebraMap ⟨_,p⟩
  rw [SigmaJoint.rel,x,mul_zero,zero_div]
  exact zero_mem _

#print axioms fresh
end
end SigmaTripleStep
