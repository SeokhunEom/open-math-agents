import SigmaTrackLogarithmic

/-! A single countable family contains every prescribed finite segment. -/

namespace SigmaTrack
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
open SigmaWidePath (Track suffix SmallChain)
open SigmaCorrespondence (Linear Both)
open SigmaRecurrence (atStep Follows)
variable {A T : ℕ → ℕ → ℕ} {d e m n j : ℕ} {a q r b z M p k : ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v : ℤ}
variable {s : Series u N}

theorem encode : ∃ (N M : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ),
    ∀ (n m : ℕ) (a q : ℕ → ℕ),∃ i,N i=n ∧ M i=m ∧
      ∀ j≤4*m+4,A i j=a j ∧ Q i j=q j := by
  obtain ⟨f,h⟩ := exists_surjective_nat (ℕ × ℕ × List ℕ × List ℕ)
  refine ⟨fun i => (f i).1,fun i => (f i).2.1,fun i j => ((f i).2.2.1[j]?).getD 0,
    fun i j => ((f i).2.2.2[j]?).getD 0,?_⟩
  intro n m a q
  let t (b : ℕ → ℕ) := List.ofFn (fun i : Fin (4*m+5) => b i.val)
  obtain ⟨i,e⟩ := h (n,m,t a,t q)
  refine ⟨i,by simp only [e],by simp only [e],?_⟩
  intro j r
  simp only [e,t,List.getElem?_ofFn,dite_eq_left (show j < 4*m+5 by omega),Option.getD_some,and_self]

lemma copy {n m : ℕ} {a q b r : ℕ → ℕ} (s : Good n m a q)
    (x : ∀ j ≤ 4*m+4,b j=a j ∧ r j=q j) : Good n m b r := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j h
    rw [(x j h).1,(x j h).2]
    exact s.1.1 j h
  · intro j h
    rw [(x j h.le).1,(x j h.le).2,(x (j+1) h).1,(x (j+1) h).2]
    exact s.1.2 j h
  intro j h
  rw [(x j h).1,(x j h).2]
  exact s.2 j h

#print axioms encode
#print axioms copy
end
end SigmaTrack
