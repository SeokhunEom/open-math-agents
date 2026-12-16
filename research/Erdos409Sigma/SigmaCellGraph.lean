import SigmaCellCovers

/-! A rich coordinate rules out both vertical lines and the exceptional list. -/

namespace SigmaCell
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
open SigmaTables (localField plain_le)
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}
open Polynomial
open SigmaMoving (Sizes OnCurve Cover Covered Matches)

lemma graph (w : Tendsto B atTop atTop) (l : Tendsto N u atTop)
    (b : ∀ᶠ i in u,Sizes (B (N i)) 42 (x i,y i))
    (p : ¬AlgebraicIndependent (localField l c) (pair u x y))
    (r : Rich u N B c x) :
    ∃ P : ℕ → ℚ[X],Small u N c P ∧ ∀ᶠ i in u,(P i).natDegree<2 ∧ Matches (P i) (x i,y i) := by
  obtain ⟨n,V,F,E,v,f,e,t⟩ := covers w l b p
  have a : ∀ᶠ i in u,(x i,y i)∉E i := by
    apply Ultrafilter.eventually_not.mpr
    intro g
    apply r (plus x y) ⟨E,e,g.and (t.mono fun _ h => h.2.2.2.1)⟩
    exact table u N (plus c (plus x y)) (fun _ a => a.2.1)
  have h : ∀ᶠ i in u,x i∉V i := by
    apply Ultrafilter.eventually_not.mpr
    exact fun g => r.not_small w l (select v (g.and (t.mono fun _ h => h.1)))
  have s : ∀ᶠ i in u,∃ P∈F i,Matches P (x i,y i) := by
    filter_upwards [a,h,t] with i k m v
    exact ((v.2.2.2.2.resolve_right k).resolve_left m)
  choose! P j z using fun i (m : ∃ P∈F i,Matches P (x i,y i)) => m
  refine ⟨P,select (n:=n) f ?_,?_⟩
  · filter_upwards [s,t] with i m b using ⟨j i m,b.2.1⟩
  filter_upwards [s,t] with i m b using ⟨b.2.2.1 _ (j i m),z i m⟩

lemma affine {P : ℚ[X]} (d : P.natDegree<2) {x y : ℕ} (f : Matches P (x,y)) :
    (y:ℚ) = P.coeff 0 + P.coeff 1*x := by
  have e : P=C (P.coeff 0)+C (P.coeff 1)*X := by
    simpa only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
      using P.as_sum_range_C_mul_X_pow' d
  change P.eval (x:ℚ)=(y:ℚ) at f
  rw [←f]
  conv_lhs => rw [e]
  simp

#print axioms graph
#print axioms affine
end
end SigmaCell
