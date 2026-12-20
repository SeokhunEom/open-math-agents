import SigmaStackLower
import SigmaStackUnits
import SigmaStackEquations

/-! A negligible-width alternative with algebraic coordinates cannot change the scale. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}
variable {B K A Q : ℕ → ℕ}
open SigmaTripleStep (Cap)
open SigmaTables (Broad input)
variable {R D Z C : ℕ → ℕ} {V : Bool → U u}
variable {T : SigmaTrack3.Track u N}

structure Test (A Q : ℕ → ℕ) (B K : ℕ → ℕ) (x y t : U u) : Prop where
  nz : t≠0
  eq : SigmaCorrespondence.Step (variableAt u A/t^2) (t*variableAt u Q) x y
  left : Fit u B K (variableAt u A/t^2)
  right : Fit u B K (t*variableAt u Q)
  first : Fit u B K x
  second : Fit u B K y

lemma down (e : AlgebraicIndependent (Tables l) (pair u A Q)) :
    AlgebraicIndependent (constants l) (pair u A Q) := by
  have i : AlgebraicIndependent (SigmaTables.localField l plain) (pair u A Q) := e
  exact i.restrictScalars (algebraMap (constants l) (SigmaTables.localField l plain)).injective

lemma Test.rigid (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Step (N i) (Q i) (A i) (R i) (D i))
    (e : ∀ᶠ i in u,Step (N i) (R i) (D i) (Z i) (C i))
    (p : ∀ᶠ i in u,Z i%3=2) (d : Cap u N D R) (m : Broad u N (input A Q))
    (i : AlgebraicIndependent (Tables l) (pair u A Q))
    (r : variableAt u R∈belongs l A Q) (z : variableAt u Z∈belongs l A Q)
    (a : ∀ᶠ i in u,B i≤N i^5)
    (b : ∀ᶠ i in u,0<B i ∧ B i*N i^2 ≤ 4*(A i*Q i^2))
    (c : Tiny u (rate N) (rate K)) (w : t∈Tables l)
    (j : Test A Q B K x y t) (ax : x∈belongs l A Q) (ay : y∈belongs l A Q) : t=1 := by
  have f := unit_ratio i (s.mono fun _ h => h.src.ap) (s.mono fun _ h => h.src.qp)
    (SigmaDouble.nat_small l (s.mono fun _ h => h.src.base)) w j.nz (good l c a j.right)
    (good l c a j.left).1
  exact SigmaBorder.independent l s e p d m (down i) r z f j.nz j.eq ax ay (good l c a j.first).1
    (good l c a j.second).1 (high l c b (s.mono fun _ h => h.src.ap.pos) j.nz j.first j.eq)

#print axioms down
#print axioms Test.rigid
end
end SigmaStack
