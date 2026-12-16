import SigmaFrameFactor

/-! The next prime base is rational over the same relatively algebraically closed coefficient field. -/

namespace SigmaFrame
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)
open SigmaRecover
variable {α β γ : U u}
variable {B : Type} [Field B] [Algebra B (U u)]
variable {F : Subfield (U u)}
variable {u₁ u₂ : ℕ → ℕ} {P₂ Q₂ : Partial l}
open SigmaCofactor (start forward shift)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}

theorem descend (l : Tendsto N u atTop) (h : F≤constants l)
    (cl : ∀ x : U u,IsAlgebraic F x → x∈F)
    (s : ∀ᶠ i in u,Chain (N i) 4 (A i) (R i)) (d : Broad u N (start R A 0))
    (n : ∀ j≤3,narrow u N A R j)
    (a₀ : IsAlgebraic (firstTwo F (atIndex A 0) (atIndex R 0)) (variableAt u (atIndex R 1))) :
    variableAt u (atIndex R 2)∈three F (atIndex A 0) (atIndex R 0) (atIndex R 1) := by
  have t : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i) :=
    s.mono fun _ v => ⟨fun j _ => v.1 j (by omega),fun j _ => v.2 j (by omega)⟩
  have y : ∀ᶠ i in u,Chain (N i) 3 (shift A 1 i) (shift R 1 i) :=
    s.mono fun _ v => ⟨fun j _ => v.1 (1+j) (by omega),fun j _ => v.2 (1+j) (by omega)⟩
  have d' := forward s d 1 (by decide)
  have g := SigmaSharp.independent l t d (j:=0) (by decide) (n _ (by decide))
  have w := SigmaSharp.independent l t d (j:=1) (by decide) (n _ (by decide))
  have p := SigmaSharp.independent l y d' (j:=1) (by decide) (n 2 (by decide))
  obtain ⟨P,Q,f⟩ := window l ((district t (fun j _ => n j (by omega)) l).mono
    fun _ a => SigmaBranch.first a) d
  have u := district y (fun j _ => n (1+j) (by omega)) l
  obtain ⟨D,E,e⟩ := window l (u.mono fun _ a => SigmaBranch.first a) d'
  obtain ⟨B,C,v⟩ := window l (SigmaBranch.second u) (forward y d' 1 (by decide))
  have j := walk t d g w (fun i _ => (n i (by omega)).1) (fun i _ => (n i (by omega)).2)
    f.basis
  have k := walk y d' w p (fun i _ => (n (1+i) (by omega)).1)
    (fun i _ => (n (1+i) (by omega)).2) e.basis
  have fixed := cl _ (algebraic_factor f e v j k w p h a₀)
  have r := (outputs f e h a₀ j).2
  have b := mul_mem ((three F (atIndex A 0) (atIndex R 0) (atIndex R 1)).algebraMap_mem
    (⟨_,inv_mem fixed⟩ : F)) r
  convert b using 1
  exact (inv_mul_cancel_left₀ (j.nonzero w) _).symm

#print axioms descend
end
end SigmaFrame
