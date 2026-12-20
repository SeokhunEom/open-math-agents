import SigmaCrossIndependent

/-! A differential window with positive slack from a bound on adjacent cofactor products. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window fee level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

lemma window (l : Tendsto N u atTop) (k : d < e)
    (s : ∀ᶠ i in u,SmallChain d e (N i) (A i) (T i))
    (v : Broad u N (start T A 0)) :
    ∃ P Q : Partial l,Window (atIndex A 0) (atIndex T 0) (atIndex T 1) (atIndex A 1) P Q := by
  have h : Generic l (budget e) (pair u (atIndex A 0) (atIndex T 0)) := independent l k s v
  have g := SigmaTables.original h
  have b := SigmaSharp.pair_broad v
  have t := s.mono fun _ p => p.two
  have y := t.mono fun _ p => SigmaTables.step p
  have f : ∀ᶠ i in u,SigmaSaving.Margin 2 e (N i) (T i) (A i) := by
    filter_upwards [s,l.eventually (eventually_ge_atTop 256)] with i p r using p.margin k r
  obtain ⟨P,Q,ax,_⟩ := SigmaTables.axes_exist g
  refine ⟨P,Q,y,b,?_,ax,?_,mem_acl.mpr
    (SigmaTables.next_base (by omega : 0<e) f (SigmaTables.broad_record t b) h)⟩
  · exact h plain (by
      refine ⟨fun _ => {()},?_,by simp [plain]⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      simpa using hn)
  refine ⟨1-SigmaCross.gap d e,?_,?_⟩
  · have c : 0 ≤ SigmaCapacity.fee e := by unfold SigmaCapacity.fee;positivity
    linarith only [room k,c]
  filter_upwards [s] with i a
  change log (A i 0)+log (T i 0)-log (T i 1) ≤ (2-(1-SigmaCross.gap d e))*log (N i)
  linarith only [a.logarithm k]

#print axioms window
end
end SigmaCrossPath

/-! Broad two-sided paths subject to a bound on adjacent cofactor products. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window fee level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

structure Track (d e : ℕ) (u : Ultrafilter ℕ) (N : ℕ → ℕ) where
  width : d<e
  A : ℤ → ℕ → ℕ
  Q : ℤ → ℕ → ℕ
  broad : ∀ j,Broad u N (fun i => A j i*Q j i^2)
  chain : ∀ j,∀ᶠ i in u,SmallChain d e (N i) (suffix A j i) (suffix Q j i)

variable (t : Track d e u N) (v : ℤ)

lemma Track.three :
    ∀ᶠ i in u,Chain (N i) 3 (suffix t.A v i) (suffix t.Q v i) :=
  (t.chain v).mono fun _ h => ⟨fun i _ => h.1.1 i (by omega),fun i _ => h.1.2 i (by omega)⟩

lemma Track.pairs : Broad u N (start (suffix t.Q v) (suffix t.A v) 0) := by
  apply (t.broad v).map SigmaStateRules.asState
  exact Eventually.of_forall fun i => by simp [suffix,SigmaStateRules.asState]

lemma Track.generic (l : Tendsto N u atTop) :
    SigmaLookup.Generic l (budget e) (pair u (t.A v) (t.Q v)) := by
  intro J c h
  simpa only [indexed,Nat.cast_zero,add_zero] using!
    SigmaCross.independent l t.width (t.chain v) (t.pairs v) c h

lemma Track.window (l : Tendsto N u atTop) :
    ∃ D E : Partial l,Window (t.A v) (t.Q v) (t.Q (v+1)) (t.A (v+1)) D E := by
  simpa only [indexed,Nat.cast_zero,add_zero,Nat.cast_one] using!
    SigmaCrossPath.window l t.width (t.chain v) (t.pairs v)

#print axioms Track.pairs
#print axioms Track.generic
#print axioms Track.window
end
end SigmaCrossPath
