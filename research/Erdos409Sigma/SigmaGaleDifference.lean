import SigmaGaleBarrier

/-! Combining two coprime moduli removes the scaling factor from the denominator and saves one logarithmic unit. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)

open SigmaExcess (excess earn earn_mean income)
open ArithmeticJacobian
variable {u : Ultrafilter ℕ} {x y : ℚ} {v : Place ℚ}
variable {n a M w : ℕ} {B ε : ℝ} {p : Place ℚ → ℝ}
variable {X Y : U u}
open SigmaExcess (split_height den_eq)
open SigmaDenominators (cost_pos)

lemma height_le (n : y≠0) : height y≤ log (y:ℝ)+2*den y := by
  have p := Rat.num_ne_zero.mpr n
  have d := y.den_pos
  have w : log (y:ℝ)=log (y.num.natAbs:ℝ)-log y.den := by
    rw [Rat.cast_def,Real.log_div (by exact_mod_cast p) (by positivity),
      Nat.cast_natAbs,Int.cast_abs,Real.log_abs]
  have u := Real.log_natCast_nonneg y.num.natAbs
  have v := Real.log_natCast_nonneg y.den
  rw [split_height,den_eq,SigmaDenominators.cost,size,w,add_max]
  exact max_le (by linarith) (by linarith)

lemma control (n : x≠0) (b : y≠0) (h : ¬Pays x y (4*ε)) (p : den x≤ε) :
    den y≤6*ε ∧ height y≤ height x+5*ε := by
  have d : excess x y<4*ε := lt_of_not_ge fun e =>
    h ⟨_,_,e,earn_mean x y,SigmaExcess.test n b⟩
  obtain ⟨c,f⟩ := SigmaExcess.control x y
  rw [den_eq] at p ⊢
  constructor <;> linarith

lemma both {L : ℕ} (n : x≠0) (b : y≠0) (i : 0< M) (j : 0< L)
    (g : M.Coprime L) (k : B≤ log M+ε) (p : den x≤ε)
    (h : ¬Pays x (M*y) (4*ε)) (e : ¬Pays x (L*y) (4*ε)) :
    den y≤12*ε ∧ height y+B≤ height x+30*ε := by
  obtain ⟨m,d⟩ := control n (mul_ne_zero (by positivity) b) h p
  have f := (control n (mul_ne_zero (by positivity) b) e p).1
  have t : den y≤12*ε := by linarith only [SigmaDouble.coprime g y,m,f]
  exact ⟨t,by linarith only [t,d,k,height_le b,SigmaDouble.stretch i b]⟩

#print axioms height_le
#print axioms control
#print axioms both
end
end SigmaGale
