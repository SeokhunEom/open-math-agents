import SigmaTablesPole

/-! The obstruction also applies to output bases depending only on the level and a subpower label. -/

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

theorem violation
    (e : ∀ᶠ i in u, Step (N i) (q i) (a i) (r i) (b i))
    (g : Generic l k (pair u a q)) (ax : axes P Q (pair u a q))
    (co : Function.Commute P Q)
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mb : boundedHeight l (rate N) (variableAt u b))
    (mq : boundedHeight l H (variableAt u q))
    (lo : ∀ᶠ i in u,rate N i≤H i) (hi : ∀ᶠ i in u,H i≤ m*rate N i)
    (al : IsAlgebraic (Surface l (pair u a q)) (variableAt u r)) :
    ∃ B : ℕ → ℝ,(B=rate N ∨ B=H) ∧ ∃ x y : U u,
      IsAlgebraic (Surface l (pair u a q)) x ∧ IsAlgebraic (Surface l (pair u a q)) y ∧
      boundedHeight l (rate N) x ∧ boundedHeight l B y ∧
      ¬ boundedHeight l B (jac P Q (variableAt u r) x y) := by
  obtain ⟨A,f,s,t,w⟩ := presentation al
  by_cases d : Small u N plain r
  · have h (v) : pair u a q v∈fieldAt A := le_acl _ (subset_adjoin ℚ A (s ⟨v,rfl⟩))
    have hb := SigmaBracketBound.cofactor (h false) (h true) w
      (large (x:=r) l (e.mono fun _ t => t.dst.lq.le)).1 (SigmaBracketBound.step e)
    exact ⟨_,Or.inr rfl,_,_,within t hb,within t (h false),mb,mq,fun z => pole e ax d z.1⟩
  obtain ⟨B,hB,x,hx,y,hy,v⟩ := tests (unavailable (j:=true) g rfl) d e g ax co
    ma mb mq lo hi f s t w
  exact ⟨B,hB,x,y,within t hx.1,within t hy.1,hx.2,hy.2,v⟩

#print axioms violation
end
end SigmaTables
