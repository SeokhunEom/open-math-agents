import SigmaSailDivisors

/-! For these bounded factorizations, capturing the prime divisors suffices. -/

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

def PrimeData (u : Ultrafilter ℕ) (x : ℕ → ℕ) : Set (U u) :=
  {v | ∃ p : ℕ → ℕ,N u p=v ∧ ∀ᶠ i in u,(p i).Prime ∧ p i∣x i}

lemma Row.factors (g : ∀ᶠ i in u,Row (M i) (x i) (t i) (a i) (q i) (r i) (y i) (b i))
    (s : PrimeData u x⊆(E : Set (U u))) : All u E x := by
  refine Row.all g (s ⟨a,rfl,?_⟩) (s ⟨q,rfl,?_⟩) ?_
  · exact g.mono fun i e => ⟨e.pa,by rw [e.input];exact dvd_mul_right ..⟩
  · filter_upwards [g] with i e
    refine ⟨e.pq,?_⟩
    rw [e.input,sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  rcases Ultrafilter.eventually_or.mp (g.mono fun _ e => e.pr) with h|h
  · rw [N_eq (S:=fun _ => 1) h,SigmaCargo.one]
    exact one_mem _
  refine s ⟨r,rfl,?_⟩
  filter_upwards [g,h] with i e v
  refine ⟨v,?_⟩
  rw [e.input,sq]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _

lemma from_prime (v : ∀ᶠ i in u,Possible (M i) (x i) (t i))
    (s : PrimeData u x⊆(E : Set (U u))) : All u E x := by
  unfold Possible at v
  choose! a q r y b g using fun i (e : ∃ a q r y b,Row (M i) (x i) (t i) a q r y b) => e
  exact Row.factors (M:=M) (t:=t) (a:=a) (q:=q) (r:=r) (y:=y) (b:=b)
    (v.mono fun i k => g i k) s

#print axioms PrimeData
#print axioms Row.factors
#print axioms from_prime
end
end SigmaSail
