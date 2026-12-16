import SigmaLocalRemainder

/-! A unit remainder modulo either input factor forces each light output to be affine over the small field. -/

namespace SigmaLocal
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
open SigmaGradeRing
open SigmaRemainder (atRoot)
open Polynomial
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u}

def Line (l : Tendsto N u atTop) (x y : U u) :=
  ∃ t∈Base l,∃ w∈Base l,y=t*x+w

lemma Line.exclude {r b : ℕ → ℕ} (h : Line l x (variableAt u r)) (g : Line l x (variableAt u b))
    (j : AlgebraicIndependent (Base l) (pair u r b)) : False := by
  obtain ⟨i,w,a,v,k⟩ := h
  obtain ⟨j',z,b,t,m⟩ := g
  exact SigmaNoTranslation.affine j w z (by rwa [k,add_sub_cancel_left])
    (by rwa [m,add_sub_cancel_left])

lemma linear (h : ∀ᶠ i in u,N i≤ p i) (e : y=x+(variableAt u p+1)*z)
    (a : x∈Base l) (b : z∈regular l) (d : Grade l y 1) :
    Line l (variableAt u p) y := by
  let w := fun i => p i+1
  have k : variableAt u w=variableAt u p+1 := by
    unfold variableAt
    rw [←map_one (liftQ u),←map_add]
    congr 1
    ext i
    simp [w]
  have r : Grade l (variableAt u w*z) 1 := by
    rw [k,eq_sub_of_add_eq' e.symm]
    exact smaller d (raise (grade_zero.mpr a) (by decide))
  have v := grade_zero.mp (lower (m:=0) r b (h.mono fun _ m => Nat.le_succ_of_le m))
  exact ⟨z,v,x+z,add_mem a v,by rw [e];ring⟩

lemma quadratic (h : ∀ᶠ i in u,N i≤ p i)
    (e : y=x+(variableAt u p^2+variableAt u p+1)*z)
    (a : Grade l x 1) (b : z∈regular l) (d : Grade l y 1) : y=x := by
  let w := SigmaThreeMin.phi ∘ p
  have r : Grade l (variableAt u w*z) 1 := by
    rw [SigmaTwoPartials.phi_lift,eq_sub_of_add_eq' e.symm]
    exact smaller d a
  have i : ∀ᶠ t in u,N t≤ w t := h.mono fun i g => by
    unfold w
    simp only [Function.comp_apply,SigmaThreeMin.phi]
    omega
  have v := grade_zero.mp (lower (m:=0) r b i)
  have f : variableAt u p∈regular l := nat_mem l _
  have c : Grade l (variableAt u p*(variableAt u p*z+z)) 1 := by
    rw [show variableAt u p*(variableAt u p*z+z)=variableAt u w*z-z by
      rw [SigmaTwoPartials.phi_lift];ring]
    exact smaller r (raise (grade_zero.mpr v) (by decide))
  have m := grade_zero.mp (lower (m:=0) c (add_mem (mul_mem f b) b) h)
  by_cases g : z=0
  · simpa [g] using e
  have j := div_mem (sub_mem m v) v
  rw [add_sub_cancel_right,mul_div_cancel_right₀ _ g] at j
  exact False.elim ((large l h).2 (grade_zero.mpr (inv_mem j)).1)

#print axioms Line.exclude
#print axioms linear
#print axioms quadratic
end
end SigmaLocal
