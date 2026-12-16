import SigmaSharpFormula

/-! Prime coordinates with ninth power bounded by the tenth power of the level furnish both margins. -/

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
open SigmaDouble
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}
variable {m n : ℕ → ℕ}
open SigmaCofactor (start shift forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ} {j : ℕ}

def near (u : Ultrafilter ℕ) (N a : ℕ → ℕ) :=
  ∀ᶠ i in u,0<a i ∧ a i^9 ≤ N i^10

lemma near.logarithm (s : near u N a) :
    ∀ᶠ i in u,rate a i ≤ 10*rate N i/9 := by
  filter_upwards [s] with i h
  have t := log_le_nat (pow_pos h.1 9) h.2
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at t
  push_cast at t
  unfold rate
  linarith only [t]

lemma near.light (s : near u N a) : low u N (variableAt u a) := by
  filter_upwards [s,s.logarithm,eventually_rep_mk u (fun i => (a i:ℚ))] with i h k p
  change (variableAt u a).rep i=(a i:ℚ) at p
  rw [p,log_nat h.1.ne']
  exact ⟨k,den_nat _⟩

lemma near.gap (s : near u N a) (t : near u N b)
    (w : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)) :
    margin u N a q r := by
  filter_upwards [s.logarithm,t.logarithm,w] with i p m e
  have ha := e.src.ap.pos
  have hq := e.src.qp.pos
  have hb := e.dst.ap.pos
  have hr := e.dst.qp.pos
  have l : a i*q i^2 ≤ b i*r i^2 := by
    have v := e.eq
    unfold SigmaThreeMin.phi at v
    nlinarith
  have z := log_le_nat (Nat.mul_pos ha (pow_pos hq 2)) l
  push_cast at z
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at z
  push_cast at z
  unfold rate at p m ⊢
  linarith only [p,m,z]

lemma near.product (s : near u N a) (t : near u N b) (l : Tendsto N u atTop) :
    ∀ᶠ i in u,a i*b i ≤ N i^3 := by
  filter_upwards [s,t,l.eventually (eventually_gt_atTop 0)] with i p q v
  apply (Nat.pow_le_pow_iff_left (by decide : 9≠0)).mp
  rw [mul_pow,←pow_mul]
  exact (Nat.mul_le_mul p.2 q.2).trans (by rw [←pow_add];exact Nat.pow_le_pow_right v (by decide))

#print axioms near.light
#print axioms near.gap
#print axioms near.product
end
end SigmaSharp
