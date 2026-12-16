import SigmaRecurrenceLogarithmic

/-! A partial field isomorphism recorded as a relation. The common field of fixed elements can be chosen separately. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}

structure Graph (L : Type) [Field L] where
  rel : L → L → Prop
  zero : rel 0 0
  one : rel 1 1
  add : ∀ {x x' y y'},rel x x' → rel y y' → rel (x+y) (x'+y')
  mul : ∀ {x x' y y'},rel x x' → rel y y' → rel (x*y) (x'*y')
  neg : ∀ {x x'},rel x x' → rel (-x) (-x')
  inv : ∀ {x x'},rel x x' → rel x⁻¹ x'⁻¹
  same : ∀ {x x'},rel x x' → (x=0 ↔ x'=0)

instance : CoeFun (Graph L) (fun _ => L → L → Prop) := ⟨Graph.rel⟩

variable {G : Graph L}

def Graph.Fixes (G : Graph L) (F : Subfield L) := ∀ x ∈ F,G x x

lemma Graph.sub (G : Graph L) (a : G x x') (b : G y y') : G (x-y) (x'-y') := by
  simpa only [sub_eq_add_neg] using G.add a (G.neg b)

lemma Graph.div (G : Graph L) (a : G x x') (b : G y y') : G (x/y) (x'/y') := by
  simpa only [div_eq_mul_inv] using G.mul a (G.inv b)

lemma Graph.eq (G : Graph L) (a : G x x') (b : G y y') : x=y ↔ x'=y' := by
  simpa only [sub_eq_zero] using G.same (G.sub a b)

lemma Graph.pow (G : Graph L) (a : G x x') (n : ℕ) : G (x^n) (x'^n) := by
  induction n with
  | zero => simpa only [pow_zero] using G.one
  | succ n ih => rw [pow_succ,pow_succ];exact G.mul ih a

lemma Graph.nat (G : Graph L) (n : ℕ) : G (n:L) (n:L) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using G.zero
  | succ n ih => rw [Nat.cast_succ];exact G.add ih G.one

#print axioms Graph.sub
#print axioms Graph.div
#print axioms Graph.eq
#print axioms Graph.pow
#print axioms Graph.nat
end
end SigmaCorrespondence
