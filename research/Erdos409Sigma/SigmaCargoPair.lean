import SigmaCargoCapture

/-! A transition with two distinct squared prime factors can be treated in either order. -/

namespace SigmaCargo
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}
variable {T : Set (U u)} {x a c y b q : ℕ → ℕ}

def G {F : Type} [CommSemiring F] (q : F) := q^2+q+1

structure Pair (w M x a q y b : ℕ) : Prop where
  room : 3*(2*w)+1 ≤ M
  level : 256≤ M
  px : x.Prime
  pa : a.Prime
  pq : q.Prime
  py : y.Prime
  bp : 0< b
  xa : x≠a
  qa : q≠a
  qx : q≠x
  low : M< x
  lowq : M< q
  high : M< y
  cap : 3*(a*(x*q)^2)≤ M^w
  eq : b*y^2+1=(a+1)*G x*G q

namespace Pair
variable {x a q y b M : ℕ} (h : Pair w M x a q y b)
include h

lemma swap : Pair w M q a x y b := by
  refine ⟨h.room,h.level,h.pq,h.pa,h.px,h.py,h.bp,h.qa,h.xa,h.qx.symm,h.lowq,h.low,h.high,?_,?_⟩
  · rw [mul_comm q];exact h.cap
  rw [h.eq];ring

lemma aux : Row w M q (a*x^2) 1 1 1 ∧ q≤ M^w := by
  have co := (Nat.coprime_primes h.pq h.pa).mpr h.qa
  have cr := (Nat.coprime_primes h.pq h.px).mpr h.qx
  have pos := mul_pos h.pa.pos (pow_pos h.px.pos 2)
  refine ⟨⟨h.pq,h.level.trans_lt h.lowq,pos,by decide,co.mul_right (cr.pow_right _),.inl rfl⟩,?_⟩
  apply le_trans _ h.cap
  rw [show 3*(a*(x*q)^2)=3*((a*x^2)*q^2) by ring]
  exact (Nat.le_self_pow (by decide : 2≠0) q).trans ((Nat.le_mul_of_pos_left _ pos).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

lemma cell : Cell w M x a (G q) y b := by
  refine ⟨h.room,h.level,h.px,h.pa,h.py,h.bp,h.xa,h.low,h.high,by unfold G;positivity,?_,?_⟩
  · have hi : G q≤3*q^2 := by
      have a := Nat.le_self_pow (by decide : 2≠0) q
      have b := h.pq.pos
      unfold G
      omega
    refine (Nat.mul_le_mul_right (a*x^2) hi).trans ?_
    rw [show 3*q^2*(a*x^2)=3*(a*(x*q)^2) by ring]
    exact h.cap
  rw [h.eq];unfold G;ring
end Pair

abbrev pairs (u : Ultrafilter ℕ) (V L : ℕ → ℕ) (w : ℕ) (x a q y b : ℕ → ℕ) :=
  ∀ᶠ i in u,Pair w (L (V i)) (x i) (a i) (q i) (y i) (b i)

def normal (u : Ultrafilter ℕ) (x a q : ℕ → ℕ) := N u a*(N u x*N u q)^2

lemma normal_swap (u : Ultrafilter ℕ) (x a q : ℕ → ℕ) :
    normal u x a q=normal u q a x := by unfold normal;rw [mul_comm (N u x)]

lemma liftG (u : Ultrafilter ℕ) (q : ℕ → ℕ) : N u (fun i => G (q i))=G (N u q) := by
  simp only [G,sq,N_add,N_mul,one]

#print axioms Pair.swap
#print axioms Pair.aux
#print axioms Pair.cell
#print axioms normal_swap
#print axioms liftG
end
end SigmaCargo
