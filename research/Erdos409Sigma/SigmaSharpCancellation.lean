import SigmaCofactorStarts

/-! Exact denominator loss under an integral scaling. -/

namespace SigmaSharp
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
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaTables (Broad plain coords input atIndex record)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : ℚ} {a q b r M T k m n D K : ℕ} {ε C B : ℝ}
open SigmaDouble
variable {w : ℕ}

def cut (M : ℕ) (z : ℚ) := Nat.gcd M z.den

lemma cut_pos (M : ℕ) (z : ℚ) : 0<cut M z :=
  Nat.gcd_pos_of_pos_right _ z.den_pos

lemma reduce_den (M : ℕ) (z : ℚ) : z.den = ((M:ℚ)*z).den * cut M z := by
  have e := Rat.den_mul_den_eq_den_mul_gcd (M:ℚ) z
  rw [Rat.num_natCast,Rat.den_natCast,one_mul,Int.natAbs_mul,Int.natAbs_natCast] at e
  refine e.trans (congrArg (fun u => ((M:ℚ)*z).den*u) (Nat.dvd_antisymm ?_ ?_))
  · have h := z.reduced.symm.coprime_dvd_left (Nat.gcd_dvd_right (M*z.num.natAbs) z.den)
    exact Nat.dvd_gcd (h.dvd_of_dvd_mul_right (Nat.gcd_dvd_left ..)) (Nat.gcd_dvd_right ..)
  exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _) (Nat.gcd_dvd_right ..)

lemma drop (M : ℕ) (z : ℚ) : den ((M:ℚ)*z) = den z - log (cut M z) := by
  rw [den_eq,den_eq,SigmaDenominators.cost,SigmaDenominators.cost,eq_sub_iff_add_eq]
  conv_rhs => rw [reduce_den M z,Nat.cast_mul,Real.log_mul
    (by exact_mod_cast ((M:ℚ)*z).den_pos.ne') (by exact_mod_cast (cut_pos M z).ne')]

def price (a q r : ℕ) (x y z : ℚ) :=
  den z-2*(den x+den y) +
    max (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ))

def income (M a q r : ℕ) (x y z : ℚ) :=
  price a q r x y z + log M - log (cut M z)

#print axioms reduce_den
#print axioms drop
end
end SigmaSharp
