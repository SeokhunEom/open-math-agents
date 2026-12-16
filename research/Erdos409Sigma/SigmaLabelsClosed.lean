import SigmaLabelsRoots
import SigmaLabelsField

/-! Relative algebraic closure for scalars of controlled height determined by a label. -/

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
open SigmaFrame SigmaSharp Polynomial
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

lemma poly_read (c : ℕ → J)
    (Q : (ℕ → ℚ)[X]) (hn : Q.map (liftQ u) ≠ 0)
    (hc : ∀ j, liftQ u (Q.coeff j) ∈ exactField u N c)
    (y : ℕ → ℚ) (he : liftQ u (Q.eval y) = 0) : liftQ u y ∈ exactField u N c := by
  let d := Q.natDegree
  let a := fun i => Q.map (Pi.evalRingHom (fun _ => ℚ) i)
  have ne : ∀ᶠ i in u, a i ≠ 0 := by
    obtain ⟨j,hj⟩ : ∃ j, (Q.map (liftQ u)).coeff j ≠ 0 := by
      by_contra! h
      apply hn
      ext j
      rw [h,coeff_zero]
    rw [coeff_map] at hj
    filter_upwards [mk_ne_zero.mp hj] with i hi hz
    have z := congrArg (fun p : ℚ[X] => p.coeff j) hz
    rw [coeff_zero] at z
    exact hi (by simpa only [a,coeff_map,Pi.evalRingHom_apply] using z)
  apply (show liftQ u y∈exactField u N c ↔ Known u N c y from of_mk).mpr
  apply roots (P:=a) (m:=d+1) (fun i => Nat.lt_succ_of_le natDegree_map_le) _ ne
  · filter_upwards [mk_eq_zero.mp he] with i hv
    change eval ((Pi.evalRingHom (fun _ => ℚ) i) y) (Q.map _) = 0
    rw [eval_map_apply]
    exact hv
  intro j
  simpa only [a,coeff_map,Pi.evalRingHom_apply] using (of_mk (u:=u) (N:=N) (c:=c) (v:=Q.coeff j)).mp (hc j)

theorem read_closed (c : ℕ → J)
    {K : Type} [Field K] (φ : K →+* U u) (cheap : ∀ a, φ a ∈ exactField u N c)
    {y : U u} (P : K[X]) (hn : P ≠ 0) (he : eval y (P.map φ) = 0) :
    y ∈ exactField u N c := by
  obtain ⟨Q,hq⟩ := Polynomial.map_surjective (liftQ u)
    (fun x => ⟨x.rep,mk_rep _⟩) (P.map φ)
  have m : Q.map (liftQ u) ≠ 0 := hq.symm ▸ (Polynomial.map_ne_zero_iff φ.injective).mpr hn
  have sm (j : ℕ) : liftQ u (Q.coeff j) ∈ exactField u N c := by
    rw [←coeff_map,hq,coeff_map]
    exact cheap _
  have r : liftQ u (Q.eval y.rep)=0 := by
    rw [←eval_map_apply,hq,show liftQ u y.rep=y from mk_rep _]
    exact he
  simpa only [liftQ,mk_rep] using poly_read (N:=N) c Q m sm y.rep r


lemma closed (x : U u) (h : IsAlgebraic (scalars l c) x) : x∈scalars l c := by
  obtain ⟨P,v,e⟩ := h
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at e
  exact ⟨SigmaVojta.closed (rate_top l) (algebraMap (scalars l c) (U u))
    (fun t => t.property.1) P v e,read_closed c (algebraMap (scalars l c) (U u))
    (fun t => t.property.2) P v e⟩

#print axioms poly_read
#print axioms read_closed
#print axioms closed
end
end SigmaLabels
