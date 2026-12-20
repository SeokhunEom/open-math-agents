import SigmaCoding3Types
import SigmaTrack3Track

/-! One bounded family of equations suffices at every integer shift. -/

namespace SigmaTrack3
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
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}

lemma Track.surfaces (t : Track u N) (l : Tendsto N u atTop) :
    ∃ (m : ℕ) (w : Fin m → Quad (Tables l)),∀ i : ℤ,∃ j,w j ≠ 0 ∧
      aeval ![variableAt u (t.A i),variableAt u (t.Q i),variableAt u (t.Q (i+1)),
        variableAt u (t.Q (i+1+1))] (w j)=0 := by
  obtain ⟨k,b,m,_,_,h⟩ := SigmaFlatCover.uniform (m:=3) (D:=2) (by decide) (by decide)
  let R (n : ℕ) (E : Finset ℕ) (V : Finset Form) :=
    ∀ a q,Chain n 3 a q → SigmaSaving.Margin 3 2 n q a → a 0*q 0^2∈E ∨ ∃ p∈V,onForm b p (a 0) (q 0) (q 1) (q 2)
  have s : ∀ᶠ n in atTop,∃ E : Finset ℕ,∃ V : Finset Form,
      E.card^(k+1)≤n^k ∧ V.card ≤ m ∧ R n E V := by
    filter_upwards [h] with n v
    obtain ⟨E,V,y,z,f,g⟩ := v
    refine ⟨E,V,y.le,z,?_⟩
    intro a q i m
    rcases g a q i m with v|⟨p,h,w⟩
    · exact .inl v
    rw [entries_eq] at w
    exact .inr ⟨p,h,(f p h).2,(f p h).1,w⟩
  obtain ⟨E,w,y,g⟩ := select R s
  refine ⟨m,fun j => transform (Tables l) (lift l (w j) b),?_⟩
  intro i
  have k : ∀ᶠ n in u,∃ j,onForm b (w j (N n)) (t.A i n) (t.Q i n) (t.Q (i+1) n) (t.Q (i+1+1) n) := by
    filter_upwards [l.eventually g,t.run i 3,
      SigmaTripleStep.margin l (t.run i 3) (t.limited i),t.broad i k E y] with n a f m z
    obtain ⟨V,v,r⟩ := a
    have a := v _ _ f m
    simp only [suffix,Nat.cast_zero,Nat.cast_one,add_zero,show (2:ℕ)=1+1 from rfl,Nat.cast_add,←add_assoc] at a
    obtain ⟨p,b,h⟩ := a.resolve_left z
    obtain ⟨j,c⟩ := r p b
    exact ⟨j,c.symm ▸ h⟩
  obtain ⟨j,g⟩ := Ultrafilter.eventually_exists_iff.mp k
  exact ⟨j,vanish l g⟩

#print axioms Track.surfaces
end
end SigmaTrack3
