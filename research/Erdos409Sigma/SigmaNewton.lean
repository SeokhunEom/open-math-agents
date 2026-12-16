import SigmaLocalBlock

/-! Divided differences on a congruence class with unit spacings after division by the modulus. -/

namespace SigmaNewton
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
open Polynomial
variable {R : Type} [CommRing R]
variable {B : R → Prop} {d : R} {k : ℕ} {x y : ℕ → R}

def Mesh (B : R → Prop) (d : R) (x : ℕ → R) :=
  ∀ i j, i<j → ∃ u v:R,x j-x i=d*u ∧ u*v=1 ∧ ∀ a,B a → B (v*a)

def Approx (k : ℕ) (d : R) (x y : ℕ → R) :=
  ∃ P : R[X], ∀ i,d^k ∣ y i-P.eval (x i)

lemma Mesh.tail (w : Mesh B d x) : Mesh B d (fun i => x (i+1)) :=
  fun i j p => w (i+1) (j+1) (Nat.add_lt_add_right p 1)

lemma difference (u v z t : R) (e : z=d*u) (a : u*v=1) (c : R) (w : R)
    (p : t=z*c+d^(k+1)*w) :
    ∃ b:R,t=z*b ∧ d^k ∣ b-c ∧ d*b=v*t := by
  refine ⟨c+d^k*(v*w),?_,⟨v*w,by ring⟩,?_⟩
  · rw [p,e,pow_succ]
    linear_combination -(d^k*d*w)*a
  rw [p,e,pow_succ]
  linear_combination -(d*c)*a

lemma peel (w : Mesh B d x) (p : Approx (k+1) d x y)
    (a : R) (m : ∀ i,B (a*y i)) (sub : ∀ i j, B i → B j → B (i-j)) :
    ∃ t : ℕ → R, Approx k d (fun i => x (i+1)) t ∧
      (∀ i,B (a*d*t i)) ∧ ∀ i,y (i+1)-y 0=(x (i+1)-x 0)*t i := by
  obtain ⟨P,h⟩ := p
  obtain ⟨Q,g⟩ := X_sub_C_dvd_sub_C_eval (a:=x 0) (p:=P)
  have aux (i : ℕ) : ∃ b:R, d^k ∣ b-Q.eval (x (i+1)) ∧ B (a*d*b) ∧
      y (i+1)-y 0=(x (i+1)-x 0)*b := by
    obtain ⟨u,v,f,l,n⟩ := w 0 (i+1) (by omega)
    obtain ⟨s,hs⟩ := h (i+1)
    obtain ⟨r,hr⟩ := h 0
    have b := congrArg (eval (x (i+1))) g
    simp only [eval_sub,eval_C,eval_mul,eval_X] at b
    obtain ⟨t,eq,j,k'⟩ := difference (k:=k) u v _ (y (i+1)-y 0) f l (Q.eval (x (i+1))) (s-r)
      (by linear_combination hs - hr + b)
    refine ⟨t,j,?_,eq⟩
    rw [mul_assoc,k',mul_left_comm,mul_sub]
    exact n _ (sub _ _ (m _) (m _))
  choose t f h i using aux
  exact ⟨t,⟨Q,f⟩,h,i⟩

theorem interpolate (sub : ∀ i j, B i → B j → B (i-j))
    (w : Mesh B d x) (p : Approx k d x y)
    (a : R) (m : ∀ i,B (a*y i)) (limit : ∀ z,B (a*d^k*z) → z=0) :
    ∃ P : R[X],∀ i,y i=P.eval (x i) := by
  induction k generalizing x y a with
  | zero =>
    refine ⟨0,fun i => ?_⟩
    rw [eval_zero]
    exact limit _ (by simpa using m i)
  | succ k ih =>
    obtain ⟨t,h,n,j⟩ := peel w p a m sub
    obtain ⟨G,f⟩ := ih w.tail h (a*d) n (by
      intro z s
      apply limit
      rwa [pow_succ',←mul_assoc])
    refine ⟨C (y 0)+(X-C (x 0))*G,?_⟩
    intro i
    simp only [eval_add,eval_mul,eval_C,eval_sub,eval_X]
    cases i with
    | zero => ring
    | succ i =>
      rw [←f i,←j i]
      ring

#print axioms Mesh.tail
#print axioms difference
#print axioms peel
#print axioms interpolate
end
end SigmaNewton
