import SigmaDuneModel

/-! Rational representatives of the two charts agree with the specialized input data. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)

open SigmaVolumeModel SigmaRelativeBudget SigmaVolumeTest
open SigmaDouble (lift Samples Sample index Choice column level shifted modulus offset slope
  Accounts source rationalDer carrier closureOf matches_pair Match)
open SigmaTables (Partial Surface constants input coords plain Broad)
open SigmaLookup (lookup)
open SigmaGenericPair (variableAt pair)
open SigmaCopies (pull pull_at)
open SigmaUltralog (Z)
variable {u v : Ultrafilter ℕ} {N a q w M : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {k K : ℕ} {t : ℕ → Sample}
variable {J I A : Type} {X Y : J → U u} {s : ℕ → A → ℕ} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {δ ε : ℝ}

lemma row_rep [Finite J] (a q w : ℕ → ℕ) (x : ℕ → J → ℚ) :
    ∀ᶠ n in u,∀ t j,
      row (a n:ℚ) (q n) (w n) (x n) t j=
      (row (variableAt u a) (variableAt u q) (variableAt u w) (lift u x) t j).rep n := by
  apply eventually_all.mpr
  intro t
  apply eventually_all.mpr
  intro j
  apply mk_eq_iff.mp
  fin_cases j <;> cases t <;> rfl

lemma jac_rep [Finite J] (M a q w : ℕ → ℕ) (x : ℕ → J → ℚ) :
    ∀ᶠ n in u,∀ t,jac (M n:ℚ) (a n) (q n) (w n) (x n) t=
      (jac (variableAt u M) (variableAt u a) (variableAt u q) (variableAt u w) (lift u x) t).rep n := by
  apply eventually_all.mpr
  intro t
  apply mk_eq_iff.mp
  symm
  cases t <;> simp only [jac,variableAt,SigmaDouble.lift,liftQ,←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),
    ←map_mul,←mk_div] <;> rfl

#print axioms row_rep
#print axioms jac_rep
end
end SigmaDune
