import SigmaAffineIndependent

/-! Transport independence to the full table field. -/

namespace SigmaAffine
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
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}

lemma row_mem (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁) (n : ℕ) (i : Fin 4) :
    row4 (variableAt u q) (variableAt u r) (variableAt u z) n i∈belongs l a q := by
  fin_cases i
  · exact source_mem l a q false
  · exact one_mem _
  · exact pow_mem f.next _
  exact contains f e.next

lemma full (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i)) (d : Broad u N (start R A 0))
    (n : ∀ j≤2,narrow u N A R j) (y : k≠0) :
    LinearIndependent (lookup l plain) (row4 (variableAt u (atIndex R 0))
      (variableAt u (atIndex R 1)) (variableAt u (atIndex R 2)) k) := by
  have g := SigmaSharp.independent l s d (j:=0) (by decide) (n _ (by decide))
  have h := SigmaSharp.independent l s d (j:=1) (by decide) (n _ (by decide))
  obtain ⟨P,Q,f,m⟩ := SigmaTables.axes_exist g
  have k0 := walk s d g h (fun j p => (n j p).1) (fun j p => (n j p).2) f
  have t := district s n l
  obtain ⟨D,E,v⟩ := window l (t.mono fun _ a => SigmaBranch.first a) d
  obtain ⟨F,G,e⟩ := window l (SigmaBranch.second t) (forward s d 1 (by decide))
  exact SigmaTables.transport v.free (fun i => mem_acl.mp (row_mem v e k i))
    (independent k0 {v with basis:=f} e m y)

#print axioms row_mem
#print axioms full
end
end SigmaAffine
