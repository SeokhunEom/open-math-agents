import SigmaCellGraph

/-! A tangent that is linear on a rich coordinate is linear on the corresponding curve. -/

namespace SigmaCell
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}
open Polynomial
open SigmaMoving (Sizes OnCurve Cover Covered Matches)

lemma second (w : Tendsto B atTop atTop)
    (b : ∀ᶠ i in u,Sizes (B (N i)) 42 (x i,y i))
    (r : Rich u N B c x) (D : Tangent l c)
    (a : D (D (variableAt u x))=0)
    (h : ∀ E : Tangent l c,E (variableAt u x)=0 → E (variableAt u y)=0) :
    D (D (variableAt u y))=0 := by
  have p : ¬AlgebraicIndependent (localField l c) (pair u x y) := by
    intro t
    obtain ⟨E,k⟩ := algebraicIndependent_iff_deriv.mp t (fun j => if j then 0 else 1)
    exact one_ne_zero ((show E (variableAt u y)=1 from k false).symm.trans
      (h E (k true)))
  obtain ⟨P,s,m⟩ := graph w l b p r
  let Z := fun j => liftQ u (fun i => (P i).coeff j)
  have j (n : ℕ) : D (Z n)=0 :=
    D.map_algebraMap ⟨Z n,show Z n∈lookup l c from read_mk.mpr
      (s.map fun t => t.coeff n)⟩
  have g : variableAt u y=Z 0+Z 1*variableAt u x := by
    unfold Z variableAt
    rw [←map_mul,←map_add]
    apply mk_eq_mk.mpr
    exact m.mono fun _ v => affine v.1 v.2
  rw [g,map_add,Derivation.leibniz,j,j,smul_zero,add_zero,zero_add,smul_eq_mul,
    Derivation.leibniz,a,j,smul_zero,smul_zero,add_zero]

#print axioms second
end
end SigmaCell
