import SigmaPlaceRegion

/-! Every broad family in the region carries an integral tangent window. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}

lemma independent (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,region (N i) (A i) (R i)) (v : Broad u N (start R A 0)) :
    Generic l 100 (pair u (atIndex A 0) (atIndex R 0)) := by
  apply SigmaCofactor.flipped
  have g : SigmaGenericPair.Diffuse u N (atIndex R 0) (atIndex A 0) := v 49
  apply SigmaGenericPair.generic l g
  filter_upwards [s] with i h
  exact ⟨h.2.2.1,h.2.1,SigmaSlab.two (i:=0) h.1 (by decide)⟩

lemma window (l : Tendsto N u atTop) (s : ∀ᶠ i in u,region (N i) (A i) (R i))
    (v : Broad u N (start R A 0)) :
    ∃ P Q : Partial l,Window (atIndex A 0) (atIndex R 0) (atIndex R 1) (atIndex A 1) P Q := by
  have h : Generic l 100 (pair u (atIndex A 0) (atIndex R 0)) := independent l s v
  have g := SigmaTables.original h
  have d := pair_broad v
  have t := s.mono fun _ p => p.1
  have e := t.mono fun _ p => SigmaTables.step p
  have f : ∀ᶠ i in u,SigmaSaving.Margin 2 3 (N i) (R i) (A i) := by
    filter_upwards [s,l.eventually (eventually_ge_atTop 256)] with i p b using p.margin b
  obtain ⟨P,Q,ax,_⟩ := SigmaTables.axes_exist g
  refine ⟨P,Q,e,d,?_,ax,s.mono fun _ p => p.room,mem_acl.mpr
    (SigmaTables.next_base (by decide : 0<3) f (SigmaTables.broad_record t d) h)⟩
  exact h plain (by
    refine ⟨fun _ => {()},?_,by simp [plain]⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using hn)

lemma distinct (s : ∀ᶠ i in u,region (N i) (A i) (R i)) :
    ∀ᶠ i in u,(atIndex R 1 i).Coprime (atIndex A 1 i) := by
  filter_upwards [s] with i t
  obtain ⟨a,b,d,_⟩ := t.1.1 1 (by decide)
  exact (Nat.coprime_primes b a).mpr (Ne.symm d)

#print axioms independent
#print axioms window
#print axioms distinct
end
end SigmaPlace
