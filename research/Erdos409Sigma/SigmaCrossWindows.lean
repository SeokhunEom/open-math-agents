import SigmaCrossCost

/-! The geometric mean condition yields both a two-transition margin and a logarithmic bound. -/

namespace SigmaCross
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)
def gap (d e : ℕ) : ℝ := (d:ℝ)/e

lemma room (k : d < e) : gap d e + 11*SigmaCapacity.fee e < 1 :=
  SigmaFourthCap.room k

def scope (d e N a b : ℕ) := (a*b)^e ≤ N^(2*(e+d))

def SmallChain (d e N : ℕ) (a q : ℕ → ℕ) :=
  Chain N 4 a q ∧ ∀ j≤3,scope d e N (a j) (a (j+1))

lemma SmallChain.edge {N : ℕ} (s : SmallChain d e N a q) (j : ℕ) (h : j≤3) :
    Edge d e N (q j) (a j) (q (j+1)) (a (j+1)) :=
  ⟨s.1.edge (by omega),s.2 _ h⟩

lemma SmallChain.three {N : ℕ} (s : SmallChain d e N a q) : Chain N 3 a q :=
  ⟨fun j h => s.1.1 _ (by omega),fun j h => s.1.2 _ (by omega)⟩

lemma SmallChain.two {N : ℕ} (s : SmallChain d e N a q) : Chain N 2 a q :=
  ⟨fun j h => s.1.1 _ (by omega),fun j h => s.1.2 _ (by omega)⟩

lemma SmallChain.cost {N : ℕ} (s : SmallChain d e N a q) :
    (a 0*q 0)^e ≤ N^(e+d)*q 1^e :=
  (s.edge 0 (by decide)).cost

lemma SmallChain.margin {N : ℕ} (k : d < e) (s : SmallChain d e N a q) (b : 256 ≤ N) :
    SigmaSaving.Margin 2 e N q a := by
  have g := (s.1.1 2 (by decide)).2.2.2.2.2.2.1.le
  refine ⟨SigmaSaving.chain_run (by decide) b s.two,?_⟩
  rw [Fin.prod_univ_two]
  change (a 0*q 0^2)^e*N ≤ (N*q 0*(q 1*q 2))^e
  calc
    _ = ((a 0*q 0)^e*N)*q 0^e := by rw [mul_right_comm,←mul_pow];congr 2;ring
    _ ≤ ((N^(e+d)*q 1^e)*N)*q 0^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.cost)
    _ = (N^(e+d+1))*(q 1^e*q 0^e) := by rw [pow_succ];ring
    _ ≤ (N^(e+e))*(q 1^e*q 0^e) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = (N*q 0*(q 1*N))^e := by rw [pow_add,mul_pow,mul_pow,mul_pow];ring
    _ ≤ _ := by gcongr


lemma SmallChain.logarithm {N : ℕ} (s : SmallChain d e N a q) (k : d < e) :
    log (a 0)+log (q 0)-log (q 1)-log N ≤ gap d e * log N := by
  have g := SigmaTables.step s.two
  have a₀ := g.src.ap.pos
  have q₀ := g.src.qp.pos
  have r₀ := g.dst.qp.pos
  have p := g.src.scale
  have t := log_le_nat (pow_pos (Nat.mul_pos a₀ q₀) e) s.cost
  push_cast at t
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at t
  unfold gap
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast (by omega : 0<e) : (0:ℝ)<e)).mpr
  push_cast at t
  linarith only [t]

#print axioms SmallChain.edge
#print axioms SmallChain.three
#print axioms SmallChain.cost
#print axioms SmallChain.margin
#print axioms SmallChain.logarithm
end
end SigmaCross
