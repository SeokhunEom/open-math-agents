import SigmaSavingConcentration

/-! Read the power margin directly from a bound on the initial state. Four transitions already suffice at quintic height. -/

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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
open SigmaPaint (Sparse)
open SigmaSieveHash (Hashed)
variable {M K D n : ℕ}
open SigmaSieve (Chain)
open MvPolynomial
open SigmaPaint (point)

lemma chain_run {q a : ℕ → ℕ} (mp : 0 < m) (big : 256 ≤ M) (e : Chain M m a q) :
    Run m M q a := by
  refine ⟨mp,?_⟩
  intro i hi
  obtain ⟨pa,pq,ne,_,_,_,low,cap⟩ := e.1 i hi.le
  obtain ⟨pb,py,_,_,_,_,high,_⟩ := e.1 (i+1) hi
  refine ⟨big,pq,pa,py,pb.pos,ne.symm,low,high,cap,?_⟩
  apply Nat.add_right_cancel (m:=1)
  rw [e.2 i hi]
  unfold nextVal
  ring

lemma range_margin {q a : ℕ → ℕ} (r : Run m M q a)
    (b : (initial q a)^D * M ≤ M^((m+2)*D)) : Margin m D M q a := by
  refine ⟨r,b.trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have p : M^m ≤ ∏ j : Fin m,q (j.val+1) := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod (s:=univ) (fun (j : Fin m) _ => (r.row j j.isLt).high.le))
  rw [add_comm m,pow_add,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ r.init.low.le) p

lemma four {q a : ℕ → ℕ} (big : 256 ≤ M) (e : Chain M 4 a q) :
    Margin 4 1 M q a := by
  have r := chain_run (by decide) big e
  apply range_margin r
  rw [pow_one,mul_one]
  exact (Nat.mul_le_mul_right M r.init.cap).trans_eq (pow_succ M 5).symm

#print axioms chain_run
#print axioms range_margin
#print axioms four
end
end SigmaSaving
