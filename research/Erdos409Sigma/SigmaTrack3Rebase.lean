import SigmaTrack3Common

/-! Use the next cofactor as a coordinate for the implicit derivative. -/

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
open SigmaPlace (prime_nz place table_mem)
open SigmaTables (ringAt)
variable {t : Track u N} (g : t.Full l) (v : ℤ)

open SigmaCorrespondence (phi Motion)
open SigmaMatch3 (Motion3)

lemma Track.last (t : Track u N) (v : ℤ) (h : t.free v l) :
    variableAt u (t.Q (v+2))∈t.field v l := by
  have k := SigmaTripleStep.last (t.run v 3) (t.pairs v) (t.limited v) (t.start v l h)
  simpa only [SigmaTripleStep.chart,Track.field,indexed,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,add_zero,zero_add] using! k

lemma reverse_basis (s : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (k : variableAt u z∈space l a q r) :
    IsAlgebraic (adjoin (constants l)
      ({variableAt u b,variableAt u q,variableAt u r} : Set (U u))) (variableAt u z) := by
  let B := adjoin (constants l) ({variableAt u b,variableAt u q,variableAt u r} : Set (U u))
  have e : variableAt u b∈B := subset_adjoin _ _ (by simp)
  have f : variableAt u q∈B := subset_adjoin _ _ (by simp)
  have g : variableAt u r∈B := subset_adjoin _ _ (by simp)
  have t : phi (variableAt u q) ∈ B := add_mem (add_mem (pow_mem f 2) f) (one_mem _)
  have m : variableAt u a∈B := by
    have k := div_mem (add_mem (mul_mem e (pow_mem g 2)) (one_mem B)) t
    rw [SigmaBracketBound.step s] at k
    change (variableAt u a+1)*phi (variableAt u q)/phi (variableAt u q)∈B at k
    rw [mul_div_cancel_right₀ _ (SigmaBorder.no_phi _)] at k
    simpa using sub_mem k (one_mem B)
  apply mem_acl.mp
  refine acl_mono (show adjoin (constants l) (Set.range (coords u (triple a q r))) ≤ B
    from adjoin_le_iff.mpr ?_) k
  rintro _ ⟨j,rfl⟩
  fin_cases j
  · exact m
  · exact f
  exact g

#print axioms Track.last
#print axioms reverse_basis
end
end SigmaTrack3
