import SigmaLocal3Good

/-! Two steps with an independent third coordinate and a partial fixing the middle base. -/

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


def triple (a q t : ℕ → ℕ) (i : ℕ) := input (a i) (q i) (t i)

lemma coords_triple (u : Ultrafilter ℕ) (a q t : ℕ → ℕ) :
    coords u (triple a q t)=![variableAt u a,variableAt u q,variableAt u t] := by
  funext j
  fin_cases j <;> rfl

def vol (u : Ultrafilter ℕ) (r z : ℕ → ℕ) := variableAt u r ^ 2 * variableAt u z

def jac (r z : ℕ → ℕ) (D : Fin 3 → Partial l) (X : Fin 3 → U u) :=
  vol u r z * cube D X

structure Context {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (a q t b r c z : ℕ → ℕ) (D : Fin 3 → Partial l) : Prop where
  step : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)
  later : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i)
  mod3 : ∀ᶠ i in u,z i%3=2
  cases : t=r ∨ t=z
  many : Broad u N (triple a q t)
  free : AlgebraicIndependent (lookup l plain) (coords u (triple a q t))
  dual : Dual D (triple a q t)
  fixed : D 0 (variableAt u r)=0
  mr : variableAt u r∈field l (triple a q t)
  cap : Tiny u (rate N) (fun i => rate a i+2*rate q i-4*rate N i)

def table (a q t b c z : ℕ → ℕ) (X : Fin 3 → U u) (i : ℕ) :=
  stage (a i) (q i) (t i) (b i) (c i) (z i) (fun j => (X j).rep i)

def data (q r z : ℕ → ℕ) (Y : U u) (i : ℕ) := slope (q i) (r i) (z i) (Y.rep i)
def loadAt (a q t r z : ℕ → ℕ) (X : Fin 3 → U u) (Y : U u) (i M : ℕ) :=
  price M (a i) (q i) (t i) (r i) (z i) (fun j => (X j).rep i) (Y.rep i)

#print axioms coords_triple
#print axioms jac
end
end SigmaJac3
