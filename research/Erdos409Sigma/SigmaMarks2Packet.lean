import SigmaMarks2Eliminate

/-! Use one short path label or list the minimum coordinate. -/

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
open SigmaGenericPair (pair)
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaTables (ringAt)
variable {t : Track u N} {W : Submodule (constants l) (U u)}
variable {x y s Y : U u} {i : ℤ}
open SigmaRigidPaths (Seen Matches OnAny charts)
open SigmaTurning (Frame total)
open Polynomial
variable {L : ℕ → Finset (ℕ → Frame)} {Z : ℕ → ℕ → Frame}
variable {X Y' : ℕ → ℕ} {J₀ : Type} {c : ℕ → J₀}

lemma products {x y n h m : ℕ} (w : x^ (12*h) ≤ n) (v : y ≤ x*m)
    (b : m^(2*h)≤ n) (r : 5≤h) : y^h ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm h 2,sq n]
  apply (Nat.pow_le_pow_left v (2*h)).trans
  rw [mul_pow]
  refine Nat.mul_le_mul ?_ b
  rcases x.eq_zero_or_pos with e|e
  · rw [e,Nat.zero_pow (by omega)];omega
  exact (Nat.pow_le_pow_right e (by omega : 2*h≤12*h)).trans w

lemma turn (w : Chain n k X Y') : SigmaTurning.Run n k Y' X := by
  refine ⟨?_,w.2⟩
  intro i d
  obtain ⟨a,q,_,_,_,na,nq,b⟩ := w.1 i d
  exact ⟨q,a,nq,na,b⟩

lemma packet {h : ℕ} (l : Tendsto N u atTop) (r : 5≤h) (s : 3≤k)
    (x : SigmaCofactor.Marked u N (atIndex T 0) (atIndex A 0) (12*h))
    (b : Broad u N (start T A 0)) (y : ∀ᶠ i in u,Chain (N i) k (A i) (T i)) :
    Short h u N (fun i => min (T i 0) (A i 0)) ∨
    ∃ Z : ℕ → ℕ → Frame,Short (3*h) u N Z ∧ ∀ᶠ i in u,Matches (N i) k (Z i) (T i) (A i) := by
  obtain ⟨n,D,d,e,w⟩ := x
  obtain ⟨B,g⟩ := eventually_atTop.1 ((SigmaRigidPaths.family k h n s r).and d)
  choose! V J L a c f u₀ u₁ using fun m (q : B ≤ m) => (g m q).1 (D m) (g m q).2 (e m)
  have t : ∀ᶠ n in atTop,(J n).card^48≤n^47 := eventually_atTop.2 ⟨B,c⟩
  have p : ∀ᶠ i in u,min (T i 0) (A i 0)∈V (N i) ∨ Seen (N i) k (L (N i)) (T i) (A i) := by
    filter_upwards [w,y,b 47 J t,l.eventually (eventually_ge_atTop B)] with i a q z b
    exact (u₀ (N i) b (T i) (A i) (turn q) a).resolve_left z
  rcases Ultrafilter.eventually_or.mp p with g|g
  · left
    refine ⟨V,?_,g⟩
    filter_upwards [d,eventually_ge_atTop B,eventually_ge_atTop ((2*n)^(2*h))] with m d e z
    exact products d (a m e) z r
  right
  choose! Z m p using fun i (q : Seen (N i) k (L (N i)) (T i) (A i)) => q
  exact ⟨Z,⟨L,eventually_atTop.2 ⟨B,f⟩,g.mono m⟩,g.mono p⟩

#print axioms products
#print axioms turn
#print axioms packet
end
end SigmaTrack3
