import SigmaWidePathPredict
import SigmaWidePathTrack

/-! All positions satisfy one of a finite set of equations over the same table field. -/

namespace SigmaWidePath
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple Path)
open SigmaBranch (Form inputAt)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form} {f : ℕ → Rule}
variable (t : Track u N) (v : ℤ)

lemma Track.surfaces (l : Tendsto N u atTop) :
    ∃ (m : ℕ) (w : Fin m → Triple (Tables l)),∀ i : ℤ,∃ j,w j ≠ 0 ∧
      aeval ![variableAt u (t.A i),variableAt u (t.Q i),variableAt u (t.Q (i+1))] (w j)=0 := by
  obtain ⟨k,m,_,_,a⟩ := SigmaSurfaceDegree.bounded
  obtain ⟨E,w,b,g⟩ := select (k:=k) (m:=m) (I:=Form) (fun N E V =>
    ∀ a q,Chain N 3 a q → (∀ j≤2,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10) →
      a 0*q 0^2∈E ∨ ∃ F∈V,SigmaSurfaceDegree.good F (a 0) (q 0) (q 1)) a
  refine ⟨m,fun j => lift l (w j) 17,?_⟩
  intro i
  have e : ∀ᶠ n in u,∃ j,SigmaSurfaceDegree.good (w j (N n)) (t.A i n) (t.Q i n) (t.Q (i+1) n) := by
    filter_upwards [l.eventually g,t.three i,t.chain i,t.broad i k E b] with n s h y z
    obtain ⟨V,d,r⟩ := s
    have h' := d _ _ h (fun j _ => y.2 j (by omega))
    simp only [suffix,Nat.cast_zero,Nat.cast_one,add_zero] at h'
    obtain ⟨F,p,f⟩ := h'.resolve_left z
    obtain ⟨j,v⟩ := r F p
    exact ⟨j,v.symm ▸ f⟩
  obtain ⟨j,h⟩ := Ultrafilter.eventually_exists_iff.mp e
  exact ⟨j,vanish l h⟩

#print axioms Track.surfaces
end
end SigmaWidePath
