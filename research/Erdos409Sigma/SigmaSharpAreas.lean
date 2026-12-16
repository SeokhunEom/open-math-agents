import SigmaSharpChange

/-! Coordinate minors have denominator smaller than every square prime. -/

namespace SigmaSharp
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
open SigmaDouble
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}
variable {m n : ℕ → ℕ}

lemma Patch.estimates (f : Patch a q r b P Q)
    (x : variableAt u m∈belongs l a q) (y : variableAt u n∈belongs l a q)
    (nz : area P Q r m n ≠ 0) :
    ∀ᶠ i in u,log ((area P Q r m n).rep i).den ≤ rate N i/8 ∧
      log ((area P Q r m n).rep i).num.natAbs + rate N i ≤ rate m i+rate n i+rate N i/100 := by
  obtain ⟨d,s⟩ := components f.step f.many f.free f.basis (mem_acl.mp x) (mem_acl.mp y)
    (nat_mem l m) (nat_mem l n) rfl nz
  filter_upwards [d (1/100) (by norm_num),s (1/100) (by norm_num),f.room,
    (rate_top l).eventually (eventually_gt_atTop 0),eventually_rep_mk u (fun i => (m i:ℚ)),
    eventually_rep_mk u (fun i => (n i:ℚ))] with i a b c p t w
  change (variableAt u m).rep i=(m i:ℚ) at t
  change (variableAt u n).rep i=(n i:ℚ) at w
  rw [t,w,Rat.cast_natCast,Rat.cast_natCast] at b
  change log ((area P Q r m n).rep i).num.natAbs+rate N i-rate m i-rate n i ≤ _ at b
  constructor
  · linarith only [a,c,p]
  linarith only [b]

lemma Patch.den_small (f : Patch a q r b P Q)
    (x : variableAt u m∈belongs l a q) (y : variableAt u n∈belongs l a q) :
    ∀ᶠ i in u,((area P Q r m n).rep i).den < N i := by
  by_cases e : area P Q r m n=0
  · filter_upwards [mk_eq_zero.mp (show liftQ u (area P Q r m n).rep=0 by rwa [mk_rep]),
      l.eventually (eventually_gt_atTop 1)] with i hi p
    rwa [hi,Rat.den_zero]
  filter_upwards [f.estimates x y e,(rate_top l).eventually (eventually_gt_atTop 0),l.eventually (eventually_gt_atTop 0)] with i h p pn
  by_contra! w
  exact (show log ((area P Q r m n).rep i).den < rate N i by linarith only [h.1,p]).not_ge
    (log_le_nat pn w)

#print axioms Patch.estimates
#print axioms Patch.den_small
end
end SigmaSharp
