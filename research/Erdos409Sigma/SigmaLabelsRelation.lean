import SigmaLabelsReadable

/-! A nonzero bounded-degree equation read from the label gives dependence. -/

namespace SigmaLabels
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
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp MvPolynomial SigmaPaint
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}
open SigmaTables (coords exps expansion witness)
variable {H : Type} [Fintype H] {v : ℕ → H → ℕ}

theorem no_relation (g : AlgebraicIndependent (exactField u N c) (coords u v))
    {P : ℕ → MvPolynomial H ℚ} (s : Known u N c P)
    (h : ∀ᶠ i in u,P i∈restrictDegree H ℚ d ∧ P i≠0 ∧ aeval (point (v i)) (P i)=0) :
    False := by
  let C := fun (t : H →₀ ℕ) i => (P i).coeff t
  let b : (H →₀ ℕ) → exactField u N c := fun t =>
    ⟨liftQ u (C t),(of_mk (u:=u) (N:=N) (c:=c) (v:=C t)).mpr (s.map fun w => w.coeff t)⟩
  let x := fun (j : H) i => (v i j:ℚ)
  let y := fun t : H →₀ ℕ => t.prod (fun j m => x j ^ m)
  have z : liftQ u (∑ t∈exps H d,C t*y t)=0 := by
    apply mk_eq_zero.mpr
    filter_upwards [h] with i hi
    rw [Finset.sum_apply]
    simpa only [Pi.mul_apply,C,y,Finsupp.prod,Finset.prod_apply,Pi.pow_apply,point,x]
      using (expansion hi.1 (point (v i))).trans hi.2.2
  have q : ∑ t∈exps H d,b t • t.prod (fun j m => coords u v j ^ m)=0 := by
    change ∑ t∈exps H d,liftQ u (C t)*t.prod (fun j m => liftQ u (x j) ^ m)=0
    simpa only [map_sum,map_mul,y,Finsupp.prod,map_prod,map_pow] using z
  rw [IntermediateField.ai_iff_li_monomials,linearIndependent_iff'] at g
  have a := g (exps H d) b q
  have r : ∀ᶠ i in u,∀ t∈exps H d,(P i).coeff t=0 := by
    rw [eventually_all_finset]
    exact fun t ht => mk_eq_zero.mp (congrArg Subtype.val (a t ht))
  obtain ⟨i,m,n⟩ := (h.and r).exists
  obtain ⟨j,w,p⟩ := witness m.1 m.2.1
  exact p (n j w)

#print axioms no_relation
end
end SigmaLabels
