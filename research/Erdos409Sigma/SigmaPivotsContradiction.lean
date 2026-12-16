import SigmaPivotsTotal

/-! No algebraically independent array under a power margin for each reduced derivative denominator. -/

namespace SigmaPivots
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
open ArithmeticJacobian
open SigmaSaving (rat)
open SigmaUltralog (N Z)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {x y b t : ℕ → I → ℕ}
variable {H : ℕ → ℝ}
variable [Fintype A] [Fintype I]
variable {q : ℕ → I → ℕ} {lvl : ℕ → ℕ} {D : ℕ}

abbrev anchor (s : ℕ → A → ℕ) (q : ℕ → I → ℕ) (n : ℕ) := Sum.elim (s n) (q n)

abbrev allVars (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) (q x : ℕ → I → ℕ) :=
  source u (anchor s q) x

theorem obstruction (l : Tendsto lvl u atTop) (p : ∀ n,0 < lvl n)
    (e : ∀ n,Valid (anchor s q n) (x n) (y n) (b n) (t n))
    (sp : ∀ n i,s n i ≤ lvl n^D) (qp : ∀ n i,q n i ≤ lvl n^5)
    (xp : ∀ n i,x n i ≤ lvl n^5) (w : ∀ n i,lvl n*x n i*q n i ≤ t n i)
    (c : D*Fintype.card A+1 ≤ Fintype.card I)
    (a : AlgebraicIndependent ℚ (allVars u s q x))
    (hy : ∀ i,Z u y i ∈ Hull (allVars u s q x))
    (h : ∀ d,Coordinates (allVars u s q x) d → ∀ i j,d (.inr i) (Z u y j) =
      if i=j then Z u b j/Z u t j else 0) : False := by
  have f : Rows u (anchor s q) x y b t := .of_forall e
  have k : ∀ i,allVars u s q x i ∈ small (rate_top l) := by
    rintro ((i|i)|i)
    · exact SigmaSieve.moderate (U₀:=lvl) (m:=D) (rate_top l) (z:=fun n => s n i)
        (fun n => (e n).par (.inl i)) (fun n => sp n i)
    · exact SigmaSieve.moderate (U₀:=lvl) (m:=5) (rate_top l) (z:=fun n => q n i)
        (fun n => (e n).par (.inr i)) (fun n => qp n i)
    exact SigmaSieve.moderate (U₀:=lvl) (m:=5) (rate_top l) (z:=fun n => x n i)
      (fun n => (e n).init i) (fun n => xp n i)
  obtain ⟨d,v⟩ := coordinates a
  have j := f.bound (rate_top l) k d v hy (h d v) (ε:=1/2) (by norm_num)
  obtain ⟨n,bn,ln⟩ := (j.and ((rate_top l).eventually
    (eventually_gt_atTop (2*charge ℚ ℚ)))).exists
  have r : rate lvl n ≤ net (anchor s q n) (x n) (t n) :=
    total (p n) (e n) (sp n) (w n) c
  linarith

#print axioms obstruction
end
end SigmaPivots
