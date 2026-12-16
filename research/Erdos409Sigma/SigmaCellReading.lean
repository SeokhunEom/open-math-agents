import SigmaCellBudget

/-! Condition the field on a second label and test membership for natural coordinates. -/

namespace SigmaCell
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
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}

lemma read_nat (l : Tendsto N u atTop) :
    variableAt u q∈localField l c ↔ Small u N c q := by
  change readOn u N c (liftQ u (fun i => (q i:ℚ))) ↔ _
  rw [read_mk]
  refine ⟨fun h => ?_,fun h => h.map fun x => (x:ℚ)⟩
  apply (h.map fun x => x.num.toNat).congr
  exact .of_forall (by simp)

lemma append (s : Small u N c f) (t : ℕ → K) : Small u N (plus c t) f := by
  intro k
  obtain ⟨V,b,p⟩ := s k
  exact ⟨fun n j => V n j.1,b.mono fun _ h j => h j.1,p⟩

lemma extend (l : Tendsto N u atTop) (c : ℕ → J) (t : ℕ → K) :
    localField l c ≤ localField l (plus c t) :=
  fun x h => append (f:=x.rep) (N:=N) (u:=u) (c:=c) h t

lemma closed {F : IntermediateField (constants l) (U u)}
    {x : U u} (m : F ≤ localField l c) (h : IsAlgebraic F x) : x∈localField l c := by
  obtain ⟨P,h,e⟩ := h
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at e
  exact SigmaTables.read_closed (l:=l) c (algebraMap F (U u)) (fun t => m t.property) P h e

lemma Extra.unit (w : Tendsto B atTop atTop) (l : Tendsto N u atTop) (c : ℕ → J) :
    Extra u N B c plain := by
  refine ⟨fun _ => {()},table u N c (fun _ _ => {()}),?_⟩
  filter_upwards [l.eventually (w.eventually (eventually_ge_atTop 1))] with i m
  simp only [plain,mem_singleton,card_singleton,true_and]
  exact one_le_pow₀ m

lemma Rich.not_small (r : Rich u N B c f) (w : Tendsto B atTop atTop)
    (l : Tendsto N u atTop) : ¬Small u N c f :=
  fun h => r _ (Extra.unit w l c) (append h _)

#print axioms read_nat
#print axioms append
#print axioms extend
#print axioms closed
#print axioms Extra.unit
#print axioms Rich.not_small
end
end SigmaCell
