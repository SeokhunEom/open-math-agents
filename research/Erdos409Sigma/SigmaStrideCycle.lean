import SigmaStridePhases

/-! A sufficiently long interlaced recurrence contradicts the translated prime cycle obstruction. -/

namespace SigmaStride
noncomputable section
open Finset Module Polynomial
open scoped Classical
open SigmaRecurrence
open SigmaTranslatedPrime (state phi Large Cycle)
open SigmaProbes (form combine compose)
open SigmaForecast (Duo Vec readAt)
open SigmaRepeat (applyRows Pattern)
variable {d p m n k r i j h L B : ℕ} {I : Type}
variable {a q : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {f : ℕ → Duo I} {C : I → Vec I} {z : Vec I}

theorem reject (u : 0<h) (g : span (d+1) h≤L)
    (w : tests (d+1)*m ≤ L) (v : (m*B+1)^(d+1)<2^m)
    (z : ∀ i ≤ period (d+1)*h+(L+d)*h,a i ≤ B ∧ q i ≤ B)
    (p : ∀ i ≤ L,(a i).Prime ∧ (q i).Prime ∧
      period (d+1)*h+1 < a i ∧ period (d+1)*h+1 < q i)
    (s : ∀ i < L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))
    (t : ∀ i ≤ period (d+1)*h,Follows c (phase a h i) L ∧ Follows c (phase q h i) L) :
    False := by
  obtain ⟨A,x⟩ := pieces u g w v (fun i j => (t i j).1) (fun i j => (z i j).1)
  obtain ⟨Q,y⟩ := pieces u g w v (fun i j => (t i j).2) (fun i j => (z i j).2)
  have e : 0 < period (d+1)*h := Nat.mul_pos (Nat.factorial_pos _) u
  have c (i : ℕ) (l : i < period (d+1)*h) : Large (period (d+1)*h) (A i) ∧
      Large (period (d+1)*h) (Q i) :=
    ⟨x.big (fun i w => ⟨(p i (w.trans g)).1,(p i (w.trans g)).2.2.1⟩) l.le,
      y.big (fun i w => ⟨(p i (w.trans g)).2.1,(p i (w.trans g)).2.2.2⟩) l.le⟩
  have f := fun j w => x.rule y (fun i r => s i (r.trans_le g)) (i:=j) w
  exact SigmaTranslatedPrime.impossible ⟨e,c,f,x.back y,active e c f (x.back y)⟩

#print axioms reject
end
end SigmaStride
