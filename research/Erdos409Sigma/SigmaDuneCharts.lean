import SigmaDuneLimited

/-! Two-coordinate charts, switching to the shifted coordinate at prime divisors of the modulus. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}

def row (a q w : F) (f : J → F) : Option J → Fin 2 → F
  | none => ![w,q]
  | some j => ![a,f j]

def jac (M a q w : F) (g : J → F) : Option J → F
  | none => 1/(M*w*q)
  | some j => g j/(a*q)

lemma row_nz {a q w : F} {f : J → F} (s : a≠0) (t : q≠0) (z : w≠0) (b : ∀ i,f i≠0)
    (j : Option J) (i : Fin 2) : row a q w f j i≠0 := by
  revert i
  rw [Fin.forall_fin_two]
  cases j <;> simp [row,s,t,z,b]

lemma jac_nz {M a q w : F} {g : J → F} (m : M≠0) (s : a≠0) (t : q≠0) (z : w≠0)
    (b : ∀ i,g i≠0) (j : Option J) : jac M a q w g j≠0 := by
  cases j <;> simp [jac,s,t,z,b,m]

lemma pair_fee (v : Place ℚ) (x y : ℚ) : penalty v ![x,y] ≤ fee x v+fee y v := by
  simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    SigmaSaving.fees v ![x,y]

#print axioms row_nz
#print axioms jac_nz
#print axioms pair_fee
end
end SigmaDune
