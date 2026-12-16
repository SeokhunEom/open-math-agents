import SigmaSharpWalk

/-! A broad family of three narrow transitions has a rational continuation in the unlabelled table field. -/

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

lemma near.cube (s : near u N a) (l : Tendsto N u atTop) :
    ∀ᶠ i in u,a i^3 ≤ N i^5 := by
  filter_upwards [s,l.eventually (eventually_gt_atTop 0)] with i h t
  apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
  rw [←pow_mul,←pow_mul]
  exact h.2.trans (Nat.pow_le_pow_right t (by decide))

def narrow (u : Ultrafilter ℕ) (N : ℕ → ℕ) (A R : ℕ → ℕ → ℕ) (j : ℕ) :=
  near u N (atIndex A j) ∧ near u N (atIndex R j)

lemma independent (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i)) (d : Broad u N (start R A 0))
    (p : j≤1) (n : narrow u N A R j) :
    Independent l A R j := by
  have g : SigmaGenericPair.Diffuse u N (atIndex R j) (atIndex A j) :=
    forward s d j (by omega) 49
  apply SigmaTables.original (k:=100)
  apply SigmaCofactor.flipped
  apply SigmaGenericPair.generic l g
  filter_upwards [s,n.1.cube l,n.2.cube l] with i h a q
  exact ⟨q,a,SigmaSlab.two (i:=j) h (by omega)⟩

abbrev triple (l : Tendsto N u atTop) (a q r : ℕ → ℕ) :=
  adjoin (constants l) {variableAt u a,variableAt u q,variableAt u r}

theorem rational (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i)) (d : Broad u N (start R A 0))
    (n : ∀ j≤2,narrow u N A R j) :
    variableAt u (atIndex R 2) ∈ triple l (atIndex A 0) (atIndex R 0) (atIndex R 1) := by
  have g := independent l s d (j:=0) (by decide) (n _ (by decide))
  have h := independent l s d (j:=1) (by decide) (n _ (by decide))
  obtain ⟨P,Q,f,_⟩ := SigmaTables.axes_exist g
  have y := walk s d g h (fun j p => (n j p).1) (fun j p => (n j p).2) f
  apply y.rational h <;> apply subset_adjoin <;> simp

#print axioms independent
#print axioms rational
end
end SigmaSharp
