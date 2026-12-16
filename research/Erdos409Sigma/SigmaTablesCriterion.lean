import SigmaTablesTests

/-! An independence criterion allowing arbitrary table coefficients of polynomial height. -/

namespace SigmaTables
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
open SigmaBracketBound (fieldAt finite_mem base_iff alg_deriv)
open SigmaJacobianPlane
open SigmaGenericPair (pair)
open SigmaOrbit (boundedHeight piece)
open SigmaThreeMin (Step)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y c s : U u} {S T A : Set (U u)} {k m : ℕ}
variable {z : Bool → U u} {H : ℕ → ℝ}
variable {P Q : Partial l}

lemma unavailable (g : Generic l k z) {j : Bool} (e : z j=variableAt u a) :
    ¬ Small u N plain a := by
  have t : SigmaLookup.Short k u N plain := by
    refine ⟨fun _ => {()},?_,by simp [plain]⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using hn
  intro h
  have m : variableAt u a∈lookup l plain := read_mk.mpr (h.map fun n => (n:ℚ))
  apply (g plain t).transcendental j
  rw [e]
  exact isAlgebraic_algebraMap (⟨_,m⟩ : lookup l plain)

theorem criterion
    (e : ∀ᶠ i in u, Step (N i) (q i) (a i) (r i) (b i))
    (g : Generic l k (pair u a q)) (dr : ¬ Small u N plain r)
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mb : boundedHeight l (rate N) (variableAt u b))
    (mq : boundedHeight l H (variableAt u q))
    (lo : ∀ᶠ i in u,rate N i≤H i) (hi : ∀ᶠ i in u,H i≤ m*rate N i)
    (keep : ∀ P Q : Partial l,axes P Q (pair u a q) →
      Function.Commute P Q →
      ∀ B : ℕ → ℝ,B=rate N ∨ B=H →
      ∀ x y : U u,IsAlgebraic (Surface l (pair u a q)) x →
        IsAlgebraic (Surface l (pair u a q)) y →
        boundedHeight l (rate N) x → boundedHeight l B y →
        boundedHeight l B (jac P Q (variableAt u r) x y)) :
    Transcendental (Surface l (pair u a q)) (variableAt u r) := by
  obtain ⟨P,Q,ax,co⟩ := axes_exist (original g)
  intro alg
  obtain ⟨A,f,s,t,w⟩ := presentation alg
  obtain ⟨B,hB,x,hx,y,hy,v⟩ := tests (unavailable (j:=true) g rfl) dr e g ax co
    ma mb mq lo hi f s t w
  exact v (keep P Q ax co B hB x y (within t hx.1) (within t hy.1) hx.2 hy.2)

#print axioms unavailable
#print axioms criterion
end
end SigmaTables
