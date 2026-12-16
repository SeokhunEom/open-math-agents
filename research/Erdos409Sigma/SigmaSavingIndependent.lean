import SigmaSavingParameters

/-! The selected congruence cannot contain enough algebraically independent rows with strict margin over the same auxiliary parameters. -/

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
variable {lvl : ℕ → ℕ} {s : ℕ → A → ℕ} {q a : ℕ → I → ℕ → ℕ}
variable {D : ℕ} {Q B : ℕ → ℕ} {c : ℕ → Fin m → ℕ}
variable [Fintype A] [Fintype I] [LinearOrder I]

theorem independent (dp : 0 < D) (l : Tendsto lvl u atTop)
    (e : ∀ n,Pack D (lvl n) (Q n) (B n) (c n) (q n) (a n))
    (sp : ∀ n i,0 < s n i ∧ s n i ≤ lvl n)
    (h : ∀ i,Z u (data Q B c) i ∈ Hull (Z u s))
    (count : 2*D*(Fintype.card A+1) ≤ Fintype.card I)
    (v : AlgebraicIndependent ℚ (Z u (fun n =>
      Sum.elim (fun p : I × Option (Fin m) => entries m (q n p.1) (a n p.1) p.2) (s n)))) :
    False := by
  have r : ∀ n i,Run m (lvl n) (q n i) (a n i) := fun n i => ((e n).row i).1
  apply obstruction (Q:=Q) (s:=s) (X:=starts q a) (r:=first q) (z:=quotients Q B c q a)
    (q:=input m q) (a:=input m a) (y:=output m q) (b:=output m a)
    (fun n => (e n).box (s n) (fun i => (sp n i).1)) l (fun n i => (sp n i).2)
    (fun n i => (r n i).init.cap) (row_independent v) (row_flow u r) (row_quotients e h)
  intro n
  exact total (m:=m) (y:=output m q n) (X:=starts q a n) (r:=first q n)
    (s:=s n) (Q:=Q n) dp ((e n).pos.trans_le (e n).le)
    (fun i => (sp n i).1) (fun i => (sp n i).2) count (e n).gain

#print axioms independent
end
end SigmaSaving
