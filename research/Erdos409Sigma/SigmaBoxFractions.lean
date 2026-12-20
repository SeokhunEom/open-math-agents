import SigmaBoxRing

/-! Ratios of evaluated codes form a field containing all the generators. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}

def Ratio (l : Tendsto N u atTop) (z : Fin d → ℕ → ℕ) (X : U u) :=
  ∃ f g,Entry l z f ∧ Entry l z g ∧ code u z g≠0 ∧ X*code u z g=code u z f

lemma Ratio.add (h : Ratio l z X) (b : Ratio l z Y) : Ratio l z (X+Y) := by
  obtain ⟨f,g,s,t,n,e⟩ := h
  obtain ⟨i,j,r,p,w,k⟩ := b
  refine ⟨_,_,(s.mul p).add (t.mul r),t.mul p,by rw [map_mul];exact mul_ne_zero n w,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,←e,←k]
  ring

lemma Ratio.mul (h : Ratio l z X) (b : Ratio l z Y) : Ratio l z (X*Y) := by
  obtain ⟨f,g,s,t,n,e⟩ := h
  obtain ⟨i,j,r,p,w,k⟩ := b
  refine ⟨_,_,s.mul r,t.mul p,by rw [map_mul];exact mul_ne_zero n w,?_⟩
  rw [map_mul,map_mul,←e,←k]
  ring

lemma Ratio.inv (h : Ratio l z X) : Ratio l z X⁻¹ := by
  by_cases e : X=0
  · rwa [e,inv_zero,←e]
  obtain ⟨f,g,s,t,n,k⟩ := h
  exact ⟨_,_,t,s,k ▸ mul_ne_zero e n,by rw [←k,inv_mul_cancel_left₀ e]⟩

lemma projected (m : variableAt u x∈small (rate_top l)) (j : Fin d)
    (f : ∀ i,args z i j=(x i:ℤ)) : Ratio l z (variableAt u x) := by
  let pol : ℕ → Param d := fun _ => MvPolynomial.X j
  have h : code u z pol=variableAt u x := by
    rw [←input x]
    apply congrArg (integral u)
    funext i
    change MvPolynomial.eval (args z i) (MvPolynomial.X j) = _
    rw [MvPolynomial.eval_X,f]
  refine ⟨pol,1,⟨table u N plain (fun _ _ => MvPolynomial.X j),h.symm ▸ m⟩,
    Entry.one l z,by simp,?_⟩
  rw [map_one,mul_one,h]

#print axioms Ratio.add
#print axioms Ratio.mul
#print axioms Ratio.inv
#print axioms projected
end
end SigmaBox
