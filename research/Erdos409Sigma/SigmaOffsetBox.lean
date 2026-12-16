import SigmaOffsetExpansion

/-! Each integral shift costs at most twenty powers of the height parameter. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
open SigmaAffineLift.Change
variable {R a b : ℤ} {K i N : ℕ} {U V : ℕ → ℤ} {L : ℕ → Change} {A₀ Q₀ : ℕ → ℕ}
set_option exponentiation.threshold 5000
variable {x₀ c s : ℤ} {j k : ℕ} {f g : Fin 4 → ℤ}

structure Data (R : ℤ) (k : ℕ) (p : Quint) : Prop where
  z : Size R (k+3) p.z
  a : Size R (k+3) p.a
  b : Size R (k+3) p.b
  c : Size R (k+3) p.c
  d : Size R (k+3) p.d
  e : Size R (k+3) p.e

lemma data (l : Size R k x₀) (i : ∀ j, Size R k (f j)) : Data R k (poly x₀ f) := by
  refine ⟨(i 0).raise (by omega),?_,?_,?_,?_,(i 3).raise (by omega)⟩
  · exact (((i 0).add (i 1)).add l).raise (by omega)
  · exact ((((i 0).add (i 1)).add (i 2)).add l).raise (by omega)
  · exact (((i 1).add (i 2)).add (i 3)).raise (by omega)
  exact ((i 2).add (i 3)).raise (by omega)

lemma adjust {m : ℤ} (l : Size R 1 s) (i : Size R (k+3) a) (n : |m| ≤ 10)
    (j : ℕ) (t : j ≤ 5) : Size R (k+10) (m*s^j*a) := by
  have p := l.big
  have r : Size R 2 m := ⟨p,n.trans (by nlinarith)⟩
  exact ((r.mul (l.pow j)).mul i).raise (by omega)

lemma adjust_one (l : Size R 1 s) (i : Size R (k+3) a) (j : ℕ) (t : j ≤ 5) :
    Size R (k+10) (s^j*a) := by
  simpa using adjust (m:=1) l i (by decide) j t

#print axioms data
#print axioms adjust
#print axioms adjust_one
end
end SigmaOffset
