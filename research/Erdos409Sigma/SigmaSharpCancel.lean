import SigmaSharpSmall

/-! The next square prime divides the numerator of the transition determinant, with no loss in the denominator. -/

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

lemma scaled_den (M : ℕ) (x : ℚ) : ((M:ℚ)*x).den ∣ x.den := by
  simpa only [Rat.den_natCast,one_mul] using Rat.mul_den_dvd (M:ℚ) x

lemma cancel {p F c : ℕ} {S J K L : ℚ} (e : (p:ℚ)*S=J)
    (h : (F:ℚ)*S=(p:ℚ)*K+(c:ℚ)*L)
    (pr : p.Prime) (f : p.Coprime F) (u : K.den<p) (v : L.den<p) :
    S.den=J.den := by
  have a : ((F:ℚ)*S).den ∣ K.den*L.den := by
    rw [h]
    exact (Rat.add_den_dvd ..).trans (Nat.mul_dvd_mul (scaled_den _ _) (scaled_den _ _))
  have b : S.den ∣ K.den*L.den*F := by
    have t := Nat.mul_dvd_mul a (show cut F S ∣ F from Nat.gcd_dvd_left ..)
    rwa [←reduce_den] at t
  have i := pr.coprime_iff_not_dvd.mpr (fun d => u.not_ge (Nat.le_of_dvd K.den_pos d))
  have j := pr.coprime_iff_not_dvd.mpr (fun d => v.not_ge (Nat.le_of_dvd L.den_pos d))
  have l : cut p S=1 := (((i.mul_right j).mul_right f).coprime_dvd_right b).gcd_eq_one
  have t := reduce_den p S
  rwa [e,l,mul_one] at t

lemma divide_num {p : ℕ} {S J : ℚ} (e : (p:ℚ)*S=J)
    (d : S.den=J.den) (m : 0<p) (n : J≠0) :
    log S.num.natAbs=log J.num.natAbs-log p := by
  have v : S≠0 := by intro b;rw [b,mul_zero] at e;exact n e.symm
  have h : log (J:ℝ)=log p+log (S:ℝ) := by
    rw [←e,Rat.cast_mul,Rat.cast_natCast,Real.log_mul (by positivity)
      (by exact_mod_cast v : (S:ℝ)≠0)]
  rw [signed _ v,signed _ n,den_eq,den_eq,SigmaDenominators.cost,SigmaDenominators.cost,d,h]
  ring

#print axioms cancel
#print axioms divide_num
end
end SigmaSharp
