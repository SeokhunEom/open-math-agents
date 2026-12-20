import SigmaEchoNegligible

/-! The output polynomial, the two logarithmic rates and all integral coefficients commute with sampling. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (Flow ShortOrder box powers source output Resonance)
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}

def numbers (u : Ultrafilter ℕ) (q : ℕ → ℕ → ℕ) (i : ℕ) := N u (q i)

lemma equation (v u : Ultrafilter ℕ) (a q r : ℕ → ℕ → ℕ) :
    combine v u (fun i => output (N u (a i)) (N u (q i)) (N u (r i)))=
      output (N (together v u) (join a)) (N (together v u) (join q))
        (N (together v u) (join r)) := by
  rw [←number,←number,←number]
  simp only [output,SigmaContact.G,←map_one (combine v u),←map_add,←map_mul,←map_pow,←map_sub]
  rfl

lemma log_rate (v u : Ultrafilter ℕ) (s x : ℕ → U u) (m n : ℤ) :
    combine v u (fun i => ((m:U u)+n*s i)*x i) =
      ((m:U (together v u))+n*combine v u s)*combine v u x := by
  rw [←map_intCast (combine v u) m,←map_intCast (combine v u) n,←map_mul,←map_add,←map_mul]
  exact compare.mpr (.of_forall fun i => by simp only [Pi.mul_apply,Pi.add_apply,Pi.intCast_apply])

#print axioms numbers
#print axioms equation
#print axioms log_rate
end
end SigmaEcho
