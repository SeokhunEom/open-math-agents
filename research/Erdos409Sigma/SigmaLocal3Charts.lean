import SigmaVolume3Shared

/-! Four rational tests in addition to the affine shift. -/

namespace SigmaLocal3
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
open SigmaThreeMin (phi)
open SigmaVolume3 (Good Profit view coeff logs)
variable {n M a q b r c z t w : ℕ} {x : Fin 3 → ℚ} {y : ℚ} {v : FinPlace ℚ}


inductive Mode where
  | base
  | middle
  | last
  | probe
deriving DecidableEq

instance : Fintype Mode := ⟨{.base,.middle,.last,.probe},by intro i; cases i <;> simp⟩

def input (a q t : ℕ) := ![a,q,t]

def stage (a q t b c z : ℕ) (x : Fin 3 → ℚ) : Mode → Fin 3 → ℚ
  | .base => ![a,q,t]
  | .middle => ![b,q,t]
  | .last => ![(c:ℚ)*z^2,q,t]
  | .probe => x

def norm (r z : ℕ) := r^2*z

def slope (q r z : ℕ) (y : ℚ) : Mode → ℚ
  | .base => 1
  | .middle => (phi q:ℚ)/r^2
  | .last => (phi q:ℚ)*phi r/r^2
  | .probe => y/norm r z

abbrev row (a q t w b c z : ℕ) (x : Fin 3 → ℚ) :=
  view (input a q t) w (stage a q t b c z x)

abbrev density (M a q t w b r c z : ℕ) (x : Fin 3 → ℚ) (y : ℚ) :=
  logs (row a q t w b c z x) (coeff M (slope q r z y))

structure Valid (M a q t w b r c z : ℕ) (x : Fin 3 → ℚ) (y : ℚ) : Prop where
  pm : 0<M
  pa : 0<a
  pq : 0<q
  pt : 0<t
  pw : 0<w
  pb : 0<b
  pr : 0<r
  pc : 0<c
  pz : 0<z
  rm : r.Coprime M
  rq : r.Coprime (phi q)
  zm : z.Coprime M
  zq : z.Coprime (phi q)
  zr : z.Coprime (phi r)
  nx : ∀ j,x j≠0
  ny : y≠0

#print axioms stage
#print axioms slope
end
end SigmaLocal3
