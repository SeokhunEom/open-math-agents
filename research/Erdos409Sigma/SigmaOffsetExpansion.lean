import SigmaOffsetWidth

/-! Explicit integral expansion about the zero of the next linear argument. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
open SigmaAffineLift.Change
variable {R a b : ℤ} {K i N : ℕ} {U V : ℕ → ℤ} {L : ℕ → Change} {A₀ Q₀ : ℕ → ℕ}
set_option exponentiation.threshold 5000
variable {x₀ c s : ℤ} {j k : ℕ} {f g : Fin 4 → ℤ}

structure Quint where
  z : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def poly (x : ℤ) (f : Fin 4 → ℤ) : Quint :=
  ⟨f 0,f 0+f 1+x,f 0+f 1+f 2+x,f 1+f 2+f 3,f 2+f 3,f 3⟩

namespace Quint

def rem0 (p : Quint) (s : ℤ) := p.z+s*p.a+s^2*p.b+s^3*p.c+s^4*p.d+s^5*p.e

def rem1 (p : Quint) (s : ℤ) := p.a+2*s*p.b+3*s^2*p.c+4*s^3*p.d+5*s^4*p.e

def quotient (p : Quint) (s : ℤ) : Fin 4 → ℤ :=
  ![p.b+3*s*p.c+6*s^2*p.d+10*s^3*p.e,p.c+4*s*p.d+10*s^2*p.e,p.d+5*s*p.e,p.e]

end Quint

theorem expand (x s t : ℤ) (f : Fin 4 → ℤ) :
    ((cubic f).eval (t+s)+x)*tri (t+s)-x =
    (poly x f).rem0 s + (poly x f).rem1 s*t +
      (cubic ((poly x f).quotient s)).eval t*t^2 := by
  simp [Quint.quotient,Quint.rem0,Quint.rem1,poly,eval_cubic,tri]
  ring

#print axioms expand
end
end SigmaOffset
