import SigmaSavingFlow

/-! A family of independent rows over the parameter field cannot gain a full logarithmic unit. -/

namespace SigmaSaving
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
open SigmaUltralog (Z N)
variable {A I J : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {X r z : ℕ → I → ℕ} {q a y b : ℕ → J → ℕ}
variable {Q lvl : ℕ → ℕ} {H : ℕ → ℝ}
variable [Fintype A] [Fintype I] [Fintype J]
variable [LinearOrder J] {R : Type} [Fintype R]

theorem obstruction (e : ∀ n, Box (lvl n) (Q n) (s n) (X n) (r n) (z n) (q n)
      (a n) (y n) (b n))
    (l : Tendsto lvl u atTop) (sp : ∀ n i, s n i ≤ lvl n)
    (xp : ∀ n i, X n i ≤ lvl n^5)
    (v : AlgebraicIndependent ℚ (roots u s X q))
    (t : Flow (Z u X) (Z u q) (Z u a))
    {B : U u} {c : R → U u} {π : I → R → J}
    (g : Quotients (Z u s) (N u Q) B c (Z u X) (Z u z) (Z u q) π)
    (w : ∀ n,rate lvl n ≤ balance (Q n) (s n) (X n) (r n) (y n)) : False := by
  have f : Boxes u lvl Q s X r z q a y b := .of_forall e
  have k : ∀ i,roots u s X q i ∈ small (rate_top l) := by
    rintro (i|i|j)
    · exact SigmaSieve.moderate (U₀:=lvl) (m:=1) (rate_top l) (z:=fun n => s n i)
        (fun n => (e n).par i) (fun n => by rw [pow_one]; exact sp n i)
    · exact SigmaSieve.moderate (U₀:=lvl) (m:=5) (rate_top l) (z:=fun n => X n i)
        (fun n => (e n).state i) (fun n => xp n i)
    exact SigmaSieve.moderate (U₀:=lvl) (m:=5) (rate_top l) (z:=fun n => q n j)
      (fun n => ((e n).step j).xp) (fun n => ((e n).step j).x_cap)
  obtain ⟨d,h⟩ := coordinates v
  have p := f.bound (rate_top l) k d h (t.mem _) g.mem (g.dual h) (t.fixed h)
    (ε:=1/2) (by norm_num)
  obtain ⟨n,bn,ln⟩ := (p.and ((rate_top l).eventually
    (eventually_gt_atTop (2*charge ℚ ℚ)))).exists
  linarith [w n]

#print axioms obstruction
end
end SigmaSaving
