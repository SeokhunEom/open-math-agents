import SigmaDoubleThreshold

/-! Fix one prime band before choosing polynomial degrees or individual affine slices. -/

namespace SigmaDouble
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
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaTables (Broad plain coords input atIndex record)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u} {k m n D K : ℕ} {ε : ℝ} {B : ℕ → ℝ}
open SigmaThreeMin (Step)

def Rule (k K : ℕ) :=
  0 < K ∧ ∀ d c : ℕ,0<c → ∃ D L,∀ᶠ n : ℕ in atTop,
    ∀ {I : Type} [Fintype I] (f : I → Bool → ℕ),
    Function.Injective f → (∀ i j,f i j ≤ n^6) →
    n^K ≤ (Fintype.card I)^(K+1) → SigmaPaint.Sparse f D L →
    SigmaSieveHash.Hashed f true n k K d c

theorem offers
    (e : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mb : boundedHeight l (rate N) (variableAt u b))
    (p : ∀ᶠ i in u,0≤B i)
    (hx : boundedHeight l (rate N) x) (hy : boundedHeight l B y)
    (bad : ¬ boundedHeight l B z) :
    ∃ ε : ℝ,0<ε ∧ ∃ k K,Rule k K ∧ profitable u N a q r x.rep y.rep z.rep ε k K := by
  obtain ⟨ε,h,d⟩ := threshold bad
  refine ⟨ε,h,choose_band (b:=b) (B:=B) h ?_ Rule (fun k =>
    SigmaSieveHash.affine_selection true (by decide) 6 k)⟩
  have ua := nat_bound ma h (e.mono fun _ t => t.src.ap.pos)
  have ub := nat_bound mb h (e.mono fun _ t => t.dst.ap.pos)
  filter_upwards [d,bounds hx h,bounds hy h,ua,ub,p,e,
    (rate_top l).eventually (eventually_ge_atTop 0)] with i w X Y A C B' t n
  refine ⟨t.src.ap.pos,t.src.qp.pos,t.dst.ap.pos,t.dst.qp.pos,?_,A,C,X.1,Y.1,X.2,Y.2,
    mul_nonneg h.le n,B',w⟩
  have v := t.eq
  unfold SigmaThreeMin.phi at v
  nlinarith

#print axioms offers
end
end SigmaDouble
