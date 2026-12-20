import SigmaPadTransport

/-! Read the convolution of a finite list of jet coefficients on rational samples. -/

namespace SigmaPad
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes
open SigmaProbes (lift sample form combine compose tables equation tensor)
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}

def raw (J : ℕ → I → A p l) (i n : ℕ) := sample (row (J n)) i

lemma read_conv {a b : ℕ → ℕ → ℚ} {x y : ℕ → A p l}
    (e : ∀ n,liftQ u (fun i => a i n)=(x n).val)
    (t : ∀ n,liftQ u (fun i => b i n)=(y n).val) (n : ℕ) :
    liftQ u (fun i => SigmaPeak.conv (a i) (b i) n)=(SigmaPeak.conv x y n).val := by
  have v : (fun i => SigmaPeak.conv (a i) (b i) n)=
      ∑ j∈antidiagonal n,(fun i => a i j.1)*(fun i => b i j.2) := by
    ext; simp [SigmaPeak.conv,Finset.sum_apply]
  rw [v,map_sum]
  change _=(A p l).subtype (∑ j∈antidiagonal n,x j.1*y j.2)
  rw [map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul,e,t];rfl

omit [Fintype I] in
lemma read_cube (J : ℕ → I → A p l) (n : ℕ) :
    lift u (fun i => cube (raw J i) n)=row (cube J n) := by
  funext j
  unfold SigmaProbes.lift cube row
  exact read_conv (a:=fun i => SigmaPeak.conv (fun t => raw J i t j.1) (fun t => raw J i t j.2.1))
    (b:=fun i t => raw J i t j.2.2)
    (fun m => read_conv (a:=fun i t => raw J i t j.1) (b:=fun i t => raw J i t j.2.1)
      (fun _ => mk_rep _) (fun _ => mk_rep _) m) (fun _ => mk_rep _) n

#print axioms read_conv
#print axioms read_cube
end
end SigmaPad
