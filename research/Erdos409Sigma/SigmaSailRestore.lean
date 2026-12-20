import SigmaSailSeries

/-! One short label and a finite collection of actual prime divisors recover all fixed positions and all divisors there. -/

namespace SigmaSail
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog
open SigmaLookup (rate rate_top Base Short lookup)
open SigmaWake (Transition quartic Strong)
open SigmaHarbor (Restorable)
open SigmaTri (cl)
open IntermediateField
variable {u : Ultrafilter ℕ} {M a q r x y b t p : ℕ → ℕ}
variable {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {X : ℕ → ℕ → ℕ} {n : ℕ}
variable {m : ℕ} {T : Set (U u)} {L : ℕ → ℕ}

def Recovery (l : Tendsto M u atTop) (X : ℕ → ℕ → ℕ) :=
  ∀ m : ℕ,∃ (T : Set (U u)) (L : ℕ → ℕ),T.Finite ∧ T⊆Observed u X ∧
    Short (m+1) u M L ∧ ∀ i,All u (cl ((lookup l L : Set (U u)) ∪ T)) (X i)

theorem restore (l : Tendsto M u atTop) (s : Track u M X)
    (b : ∀ᶠ j in u,0< X 0 j ∧ X 0 j≤ M j^n) : Recovery l X := by
  obtain ⟨E,z,_,_,v,w⟩ := SigmaWake.seed l b
  intro m
  obtain ⟨T,L,t,_,k,g⟩ := w m
  rw [←Set.union_insert] at g
  obtain ⟨R,f,d,r⟩ := SigmaHarbor.prune (W:=Observed u X)
    (S:=(lookup l L : Set (U u))) (t.insert (N u (X 0))) (fun _ x => g (s.known v z x))
  exact ⟨R,L,f,d,k,s.all r⟩

#print axioms Recovery
#print axioms restore
end
end SigmaSail
