import SigmaStateRulesMargin

/-! A logarithmic union preserves a power saving. -/

namespace SigmaStateRules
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
variable {I J K H : Type} {V W : ℕ → Finset J}
variable {X : ℕ → I → Prop} {Y : I → K} {P : ℕ → I → J → Prop} {g : ℕ → I}

abbrev count (N : ℕ) := Nat.log 2 (N^5+1)+1

lemma cost (L h : ℕ) : ∀ᶠ N : ℕ in atTop,(L*count N)^h ≤ N := by
  obtain ⟨D,t⟩ := SigmaSieve.log_small ((h*2)*6)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop D,
    eventually_ge_atTop (L^(h*2))] with N a b d
  have j : N ≤ N^5 := Nat.le_self_pow (by decide) _
  have r : N^5+1 ≤ N^6 := by
    rw [show N^6=N^5*N from pow_succ N 5]
    have v := Nat.mul_le_mul_left (N^5) a
    omega
  have w : (count N)^(h*2) ≤ N := by
    apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    rw [←pow_mul]
    exact (t _ (by omega)).trans r
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←pow_mul,mul_pow,sq]
  exact Nat.mul_le_mul d w

lemma many {I J : Type} [DecidableEq J] {N d : ℕ} {V : Finset I} (E : I → Finset J)
    (t : V.card^(2*(d+1)) ≤ N) (m : ∀ i∈V,(E i).card^(d+1) ≤ N^d) :
    (V.biUnion E).card^(2*d+1+1) ≤ N^(2*d+1) := by
  rcases V.eq_empty_or_nonempty with e|l
  · simp [e]
  obtain ⟨w,p,h⟩ := exists_mem_eq_sup V l (fun i => (E i).card)
  have r : (V.biUnion E).card ≤ V.card*(E w).card :=
    card_biUnion_le_card_mul _ _ _ (fun i e => (le_sup (f:=fun j => (E j).card) e).trans h.le)
  apply (Nat.pow_le_pow_left r _).trans
  rw [show 2*d+1+1=2*(d+1) by omega,mul_pow]
  have g : (E w).card^(2*(d+1)) ≤ N^(2*d) := by
    rw [Nat.mul_comm 2 (d+1),Nat.mul_comm 2 d,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (m w p) _
  rw [pow_succ' N]
  exact Nat.mul_le_mul t g

lemma add_errors {k d N : ℕ} {V W : Finset ℕ}
    (h : V.card^(k+1) ≤ N^k) (g : W.card^(d+1) ≤ N^d)
    (p : 2^(2*(k+d+1))≤N) :
    (V∪W).card^(2*(k+d+1)) ≤ N^(2*(k+d+1)-1) := by
  have y : 0<N := lt_of_lt_of_le (by positivity) p
  apply SigmaPrefixList.double _ _ (by omega) p
  · exact SigmaPrefixList.relax (m:=k+1) y (by omega) h (by omega)
  exact SigmaPrefixList.relax (m:=d+1) y (by omega) g (by omega)

abbrev asState (e : ℕ × ℕ) := e.2*e.1^2

#print axioms cost
#print axioms many
#print axioms add_errors
end
end SigmaStateRules
