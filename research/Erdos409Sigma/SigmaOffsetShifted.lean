import SigmaOffsetBox

/-! Size bounds for the two remainders and the four quotient coefficients. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
open SigmaAffineLift.Change
variable {R a b : ℤ} {K i N : ℕ} {U V : ℕ → ℤ} {L : ℕ → Change} {A₀ Q₀ : ℕ → ℕ}
set_option exponentiation.threshold 5000
variable {x₀ c s : ℤ} {j k : ℕ} {f g : Fin 4 → ℤ}
variable {p : Quint}

lemma Data.rem0 (d : Data R k p) (l : Size R 1 s) : Size R (k+20) (p.rem0 s) := by
  have v := l.mul d.a
  exact (((((d.z.add v).add (adjust_one l d.b 2 (by decide))).add
    (adjust_one l d.c 3 (by decide))).add (adjust_one l d.d 4 (by decide))).add
      (adjust_one l d.e 5 (by decide))).raise (by omega)

lemma Data.rem1 (d : Data R k p) (l : Size R 1 s) : Size R (k+20) (p.rem1 s) := by
  have w : Size R (k+10) (2*s*p.b) := by
    simpa using adjust (m:=2) l d.b (by decide) 1 (by decide)
  exact ((((d.a.add w).add (adjust (m:=3) l d.c (by decide) 2 (by decide))).add
    (adjust (m:=4) l d.d (by decide) 3 (by decide))).add
    (adjust (m:=5) l d.e (by decide) 4 (by decide))).raise (by omega)

lemma Data.coefs (d : Data R k p) (l : Size R 1 s) (i : Fin 4) :
    Size R (k+20) (p.quotient s i) := by
  have u : Size R (k+10) (3*s*p.c) := by
    simpa using adjust (m:=3) l d.c (by decide) 1 (by decide)
  have v : Size R (k+10) (4*s*p.d) := by
    simpa using adjust (m:=4) l d.d (by decide) 1 (by decide)
  have w : Size R (k+10) (5*s*p.e) := by
    simpa using adjust (m:=5) l d.e (by decide) 1 (by decide)
  fin_cases i
  · exact (((d.b.add u).add (adjust (m:=6) l d.d (by decide) 2 (by decide))).add
      (adjust (m:=10) l d.e (by decide) 3 (by decide))).raise (by omega)
  · exact ((d.c.add v).add (adjust (m:=10) l d.e (by decide) 2 (by decide))).raise (by omega)
  · exact (d.d.add w).raise (by omega)
  exact d.e.raise (by omega)

#print axioms Data.rem0
#print axioms Data.rem1
#print axioms Data.coefs
end
end SigmaOffset
