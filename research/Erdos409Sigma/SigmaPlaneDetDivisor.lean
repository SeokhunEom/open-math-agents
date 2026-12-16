import SigmaPlaneDetLift

/-! Each common packet satisfies the two-variable determinant valuation bound. -/

namespace SigmaPlaneDet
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
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open Matrix
open SigmaCertificates (Constraint survive)
open SigmaCertificates (Good Chart key Survives args floorP base integral height_bound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ → ι → ℕ} {v : ℕ → K}

lemma divisor {t : ℕ} (F : Charts u N a q W) (f : ι → ℕ) (b : ι)
    (s : ∀ j k,label F p (f j)=label F p (f k))
    (h : (p (f b)).Prime) (e : ∀ j,Ready F (f j) (p (f j))) (w : Weight ι t) :
    (p (f b):ℤ)^t ∣ (Matrix.of fun i j => ints W (f i) j).det := by
  let m := p (f b)
  have y (i : ι) : p (f i)=m := congrArg (fun z => z.1.2.1) (s i b)
  have g (i : ι) : a (f i)%m=a (f b)%m := by
    have t : a (f i)%p (f i)=a (f b)%m := congrArg (fun z => z.1.2.2.1) (s i b)
    rwa [y i] at t
  have k (i : ι) : q (f i)%m=q (f b)%m := by
    have t : q (f i)%p (f i)=q (f b)%m := congrArg (fun z => z.1.2.2.2) (s i b)
    rwa [y i] at t
  have v (j : ι) : ∃ P : Param 2,∀ i,MvPolynomial.eval (args a q (f i)) P ≡
      ints W (f i) j [ZMOD (m:ℤ)^t] := by
    apply lift_all (Q:=(F j).P (f b)) (a:=a ∘ f) (q:=q ∘ f)
      (x:=fun i => W (f i) j) (m:=m) b h _ g k _ t
    · intro i
      have u : (F j).P (f i)=(F j).P (f b) := congrArg (fun z => z.2.1 j) (s i b)
      rw [←u,←y i]
      exact e i j
    intro i
    have u : W (f i) j%p (f i)=W (f b) j%m := congrArg (fun z => z.2.2 j) (s i b)
    rwa [y i] at u
  choose P z using v
  apply implicit w (args a q ∘ f) (args a q (f b)) _ P _ (fun i j => z j i)
  intro i j
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  fin_cases j
  · simpa [args] using SigmaLabels.cast_equal (g i)
  simpa [args] using SigmaLabels.cast_equal (k i)

#print axioms divisor
end
end SigmaPlaneDet
