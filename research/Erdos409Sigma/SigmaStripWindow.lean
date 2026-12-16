import SigmaStripArm

/-! The pair of transition identities gives the required extension estimates for either orientation. -/

namespace SigmaStrip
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
open SigmaTwoPartials (slope phi_lift slope_lift unit_slope)
open SigmaThreeMin (phi Step)
open SigmaDirections (Run)

variable {u v : Ultrafilter ℕ} {N M q a r b z c : ℕ → ℕ} {C : ℕ → ℕ}
variable {l : Tendsto N u atTop} {f : ℕ → ℕ} {x : Fin 3 → U u}
variable (h : Run u C N q a r b z c)
include h

theorem branchA (l : Tendsto N u atTop) (cp : SigmaEnvelope.Cap C)
    (p : AlgebraicIndependent ℚ (axes u q a r)) :
    Arm l (axes u q a r) (variableAt u q) (variableAt u a) (variableAt u r) := by
  let y := axes u q a r
  refine ⟨h.sat l cp p,axis y 0,axis y 1,axis y 2,
    mobile l cp (h.mono fun _ s => ⟨s.e.src.lq,s.hq⟩),?_⟩
  intro I i w δ g m k
  obtain ⟨d,e,u'⟩ := g
  let W := extend w (variableAt u a)
  have n : variableAt u a∈Hull W := axis W (.inr ())
  have j : variableAt u q∈Hull W := inc m
  have t : Grade l (variableAt u a) 1 :=
    mobile l cp (h.mono fun _ s => ⟨s.e.src.la,s.ha⟩)
  have l' := SigmaBracketBound.step (h.mono fun _ s => s.e)
  have b' := SigmaTripleCharts.state j n l'
  have de : δ (variableAt u b*variableAt u r^2)=variableAt u (phi ∘ q) := by
    rw [eq_sub_of_add_eq l',phi_lift]
    simp only [map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
      smul_eq_mul,nsmul_eq_mul,k.own,k.zero m]
    ring
  obtain ⟨r',c'⟩ := SigmaAddCoordinate.arm u' cp h.rowA h.target t (transverse k) b' k de
  refine ⟨hull_le ?_,c'⟩
  intro i
  fin_cases i
  · exact j
  · exact n
  exact r'.1

theorem branchQ (l : Tendsto N u atTop) (cp : SigmaEnvelope.Cap C)
    (p : AlgebraicIndependent ℚ (axes u q a r)) :
    Arm l (axes u q a r) (variableAt u a) (variableAt u q) (variableAt u r) := by
  let y := axes u q a r
  refine ⟨h.sat l cp p,axis y 1,axis y 0,axis y 2,
    mobile l cp (h.mono fun _ s => ⟨s.e.src.la,s.ha⟩),?_⟩
  intro I i w δ g m k
  obtain ⟨d,e,u'⟩ := g
  let W := extend w (variableAt u q)
  have n : variableAt u q∈Hull W := axis W (.inr ())
  have j : variableAt u a∈Hull W := inc m
  have t : Grade l (variableAt u q) 1 :=
    mobile l cp (h.mono fun _ s => ⟨s.e.src.lq,s.hq⟩)
  have l' := SigmaBracketBound.step (h.mono fun _ s => s.e)
  have b' := SigmaTripleCharts.state n j l'
  have de : δ (variableAt u b*variableAt u r^2)=variableAt u (fun i => slope (q i) (a i)) := by
    rw [eq_sub_of_add_eq l',slope_lift]
    simp only [map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
      smul_eq_mul,nsmul_eq_mul,k.own,k.zero m]
    ring
  obtain ⟨r',c'⟩ := SigmaAddCoordinate.arm u' cp (h.rowQ l cp) h.target t (transverse k) b' k de
  refine ⟨hull_le ?_,c'⟩
  intro i
  fin_cases i
  · exact n
  · exact j
  exact r'.1

#print axioms branchA
#print axioms branchQ
end
end SigmaStrip
