import SigmaStackTransfer
import SigmaStackInside

/-! There is no sequence of scaled alternatives with shrinking positive root exponents. -/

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

theorem diagonal [FiniteDimensional (constants l) W]
    (r₀ : ∀ x∈W,x∈(adjoin (constants l) (Set.range V)).acl)
    (m₀ : ∀ j,variableAt u (a j)∈W) (m₁ : ∀ j,variableAt u (q j)∈W)
    (m₂ : ∀ j,AlgebraicIndependent (Tables l) (pair u (a j) (q j)))
    (m₃ : ∀ j,variableAt u (z j)∈W) (m₄ : ∀ j,variableAt u (w j)∈W)
    (s : ∀ j,∀ᶠ i in u,Step (N i) (q j i) (a j i) (z j i) (b j i))
    (e : ∀ j,∀ᶠ i in u,Step (N i) (z j i) (b j i) (w j i) (c j i))
    (p₀ : ∀ j,∀ᶠ i in u,w j i%3=2) (d : ∀ j,Cap u N (b j) (z j))
    (m : ∀ j,Broad u N (input (a j) (q j))) (y : ∀ᶠ i in u,B i≤N i^5)
    (r : ∀ j,∀ᶠ i in u,0<B i ∧ B i*N i^2 ≤ 4*(a j i*q j i^2))
    (mt : ∀ j,h j∈Tables l) (mx : ∀ j,f j∈W) (my : ∀ j,g j∈W)
    (t : ∀ j,Test (a j) (q j) B (width (j+1) N) (f j) (g j) (h j))
    (n : ∀ j,h j≠1) : False := by
  obtain ⟨v,p⟩ := exists_stack u
  have i := p.transfer t
  have k := p.stepped s
  have j := p.stepped e
  have q₀ := p.thin l
  have a₀ : ∀ᶠ i in v,size B i ≤ size N i^5 :=
    p _ (.of_forall fun _ => by simpa only [size,gather_pair] using y)
  apply p.not_one n
  exact Test.rigid (p.top l) k j
    (p _ (.of_forall fun j => by simpa only [gather_pair] using p₀ j))
    (p.cap d) (p.many m) (p.free r₀ m₀ m₁ m₂)
    (p.prime r₀ m₀ m₁ m₂ k m₃ (k.mono fun _ h => h.dst.base))
    (p.prime r₀ m₀ m₁ m₂ k m₄ (j.mono fun _ h => h.dst.base)) a₀
    (p _ (.of_forall fun j => by simpa only [size,gather_pair] using r j))
    q₀ (p.tables l mt) i
    (p.closure r₀ m₀ m₁ m₂ k mx (good (p.top l) q₀ a₀ i.first).2)
    (p.closure r₀ m₀ m₁ m₂ k my (good (p.top l) q₀ a₀ i.second).2)

#print axioms diagonal
end
end SigmaStack
