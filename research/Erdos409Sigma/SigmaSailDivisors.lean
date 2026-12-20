import SigmaSailAdjacent
import SigmaSailPower

/-! Membership of all varying divisors is stable under products of the represented integers. -/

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

def All (u : Ultrafilter ℕ) (E : IntermediateField ℚ (U u)) (x : ℕ → ℕ) :=
  ∀ p : ℕ → ℕ,(∀ᶠ i in u,p i∣x i) → N u p∈E

lemma All.single (v : N u q∈E) (d : ∀ᶠ i in u,q i=1 ∨ (q i).Prime) : All u E q := by
  intro p h
  have m : ∀ᶠ i in u,p i=1 ∨ p i=q i := by
    filter_upwards [h,d] with i g j
    rcases j with w|w
    · rw [w] at g; exact .inl (Nat.eq_one_of_dvd_one g)
    exact (Nat.dvd_prime w).mp g
  rcases Ultrafilter.eventually_or.mp m with j|j
  · rw [N_eq (S:=fun _ => 1) j,SigmaCargo.one]
    exact one_mem _
  rw [N_eq j]
  exact v

lemma All.mul (d : All u E a) (g : All u E q) : All u E (fun i => a i*q i) := by
  intro p h
  choose! e f t using fun i (k : p i∣a i*q i) => Nat.dvd_mul.mp k
  rw [N_eq (S:=fun i => e i*f i) (h.mono fun i k => (t i k).2.2.symm),N_mul]
  exact mul_mem (d e (h.mono fun i k => (t i k).1)) (g f (h.mono fun i k => (t i k).2.1))

lemma Row.all (g : ∀ᶠ i in u,Row (M i) (x i) (t i) (a i) (q i) (r i) (y i) (b i))
    (h : N u a∈E) (k : N u q∈E) (j : N u r∈E) : All u E x := by
  have l := (All.single k (g.mono fun _ e => .inr e.pq)).mul
    (All.single j (g.mono fun _ e => e.pr))
  have m := (All.single h (g.mono fun _ e => .inr e.pa)).mul (l.mul l)
  intro p z
  exact m p ((z.and g).mono fun _ e => by simpa only [e.2.input,sq] using e.1)

theorem forward (h : Strong l E) (v : ∀ᶠ i in u,Possible (M i) (x i) (t i))
    (s : N u x∈E) : All u E x ∧ N u t∈E := by
  unfold Possible at v
  choose! a q r y b g using fun i (e : ∃ a q r y b,Row (M i) (x i) (t i) a q r y b) => e
  have e : ∀ᶠ i in u,Row (M i) (x i) (t i) (a i) (q i) (r i) (y i) (b i) :=
    v.mono fun i k => g i k
  obtain ⟨u',v',w,m⟩ := process h e s
  exact ⟨Row.all e u' v' w,m⟩

#print axioms All
#print axioms All.single
#print axioms All.mul
#print axioms Row.all
#print axioms forward
end
end SigmaSail
