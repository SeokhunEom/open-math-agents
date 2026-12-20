import SigmaJac3Basic

/-! Logarithmic estimates on three test functions. -/

namespace SigmaJac3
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


def bracket (r z : ℕ → ℕ) (D : Fin 3 → Partial l) (x y w : U u) :=
  jac r z D ![x,y,w]

def ok (l : Tendsto N u atTop) (a q t : ℕ → ℕ) (x : U u) :=
  x∈field l (triple a q t) ∧ x∈regular l

variable (h : Context a q t b r c z D)
include h


lemma Context.test (m : ok l a q t x) (n : ok l a q t y) (d : ok l a q t w)
    (e : Y=bracket r z D x y w) (f : Y≠0) :
    Tiny u (rate N) (fun i => testAt a q t r z ![x,y,w] Y i+rate N i) := by
  refine (h.basic (X:=![x,y,w]) ?_ ?_ e f).2
  · intro j
    fin_cases j
    · exact m.1
    · exact n.1
    exact d.1
  · intro j
    fin_cases j
    · exact m.2
    · exact n.2
    exact d.2

lemma Context.admits (m : ok l a q t x) (n : ok l a q t y) (d : ok l a q t w) :
    bracket r z D x y w∈regular l := by
  apply h.reg (X:=![x,y,w])
  · intro j
    fin_cases j
    · exact m.1
    · exact n.1
    exact d.1
  · intro j
    fin_cases j
    · exact m.2
    · exact n.2
    exact d.2

#print axioms Context.test
#print axioms Context.admits
end
end SigmaJac3
