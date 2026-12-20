import SigmaSailPrime

/-! The starting value itself need not be retained once all observed prime factors are available. -/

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

def Track (u : Ultrafilter ℕ) (M : ℕ → ℕ) (X : ℕ → ℕ → ℕ) :=
  ∀ i,∀ᶠ j in u,Possible (M j) (X i j) (X (i+1) j)

def Observed (u : Ultrafilter ℕ) (X : ℕ → ℕ → ℕ) := ⋃ i,PrimeData u (X i)

lemma Track.known (s : Track u M X) (h : Strong l E) (t : N u (X 0)∈E) :
    Observed u X⊆(E : Set (U u)) := by
  have k : ∀ i,N u (X i)∈E := by
    intro i
    induction i with
    | zero => exact t
    | succ i ih => exact (forward h (s i) ih).2
  rintro v b
  obtain ⟨i,p,rfl,w⟩ := Set.mem_iUnion.mp b
  exact (forward h (s i) (k i)).1 p (w.mono fun _ d => d.2)

lemma Track.all (s : Track u M X) (k : Observed u X⊆(E : Set (U u))) :
    ∀ i,All u E (X i) := by
  intro i
  exact from_prime (s i) (Set.Subset.trans (Set.subset_iUnion (fun j => PrimeData u (X j)) i) k)

lemma Track.self (s : Track u M X) :
    N u (X 0)∈cl (Observed u X) := by
  have e : Observed u X ⊆ (cl (Observed u X) : Set (U u)) :=
    fun _ m => le_acl _ (subset_adjoin ℚ _ m)
  exact s.all e 0 (X 0) (.of_forall fun _ => dvd_refl _)

#print axioms Track
#print axioms Observed
#print axioms Track.known
#print axioms Track.all
#print axioms Track.self
end
end SigmaSail
