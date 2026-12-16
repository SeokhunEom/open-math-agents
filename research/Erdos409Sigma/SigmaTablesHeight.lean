import SigmaTablesRoom

/-! Two light cofactors imply algebraicity of the second base at full size, with no restriction on the base height beyond the quintic cap. -/

namespace SigmaTables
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
open SigmaSaving (entries Margin initial)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A : ℕ → ℕ → ℕ} {m D k : ℕ}
open SigmaGenericPair (pair)
open SigmaOrbit (boundedHeight)
open SigmaThreeMin (Step)

abbrev input (a q : ℕ → ℕ) (n : ℕ) (j : Bool) := if j then a n else q n

lemma actual_height (l : Tendsto N u atTop) {q : ℕ → ℕ} (p : ∀ᶠ i in u,0<q i) :
    boundedHeight l (rate q) (variableAt u q) := by
  refine ⟨nat_mem l q,?_⟩
  apply (Tiny.const (rate_top l) 0).mono
  filter_upwards [p,eventually_rep_mk u (fun i => (q i:ℚ))] with i h e
  change height ((liftQ u (fun j => (q j:ℚ))).rep i) - rate q i ≤ 0
  rw [show (liftQ u (fun j => (q j:ℚ))).rep i=(q i:ℚ) from e,log_nat h.ne',rate,sub_self]

lemma algebraic_next
    (e : ∀ᶠ i in u,Step (N i) (atIndex Q 0 i) (atIndex A 0 i) (atIndex Q 1 i) (atIndex A 1 i))
    (s : ∀ᶠ i in u,SigmaSieve.Chain (N i) 2 (A i) (Q i))
    (d : Broad u N (record Q A 2)) (g : Generic l k (pair u (atIndex A 0) (atIndex Q 0)))
    (ma : boundedHeight l (rate N) (variableAt u (atIndex A 0)))
    (mb : boundedHeight l (rate N) (variableAt u (atIndex A 1))) :
    IsAlgebraic (Surface l (pair u (atIndex A 0) (atIndex Q 0))) (variableAt u (atIndex Q 1)) := by
  refine next_base (D:=2) (by decide) ?_ d g
  have x := room (x:=atIndex A 0) (e.mono fun _ t => t.src.ap.pos) ma
  have y := room (x:=atIndex A 1) (e.mono fun _ t => t.dst.ap.pos) mb
  filter_upwards [x,y,s,l.eventually (eventually_ge_atTop 256)] with i a b r p
  apply low_product p r
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow,sq (N i^3)]
  exact Nat.mul_le_mul a b

#print axioms actual_height
#print axioms algebraic_next
end
end SigmaTables
