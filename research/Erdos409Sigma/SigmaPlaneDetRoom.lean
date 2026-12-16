import SigmaPlaneDetDivisor

/-! Every broad narrow chain has enough latitude in the choice of prime modulus. -/

namespace SigmaPlaneDet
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
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open Matrix
open SigmaCertificates (Constraint survive)
open SigmaCertificates (Good Chart key Survives args floorP base integral height_bound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ → ι → ℕ} {v : ℕ → K}
variable {t : ℕ}

def Room (l : Tendsto N u atTop) (a q : ℕ → ℕ) :=
  near u N a ∧ near u N q ∧ ∀ (G : ℕ → ℕ → Prop),Constraint u N G →
    ∃ p : ℕ → ℕ,Survives l a q p ∧ ∀ᶠ i in u,(p i).Prime ∧ floorP (N i)<p i ∧ G i (p i)

theorem room (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i)) (d : Broad u N (start T A 0))
    (n : ∀ j≤2,narrow u N A T j) :
    Room l (atIndex A 0) (atIndex T 0) := by
  have g := SigmaSharp.independent l s d (j:=0) (by decide) (n _ (by decide))
  have h := SigmaSharp.independent l s d (j:=1) (by decide) (n _ (by decide))
  obtain ⟨P,Q,f,_⟩ := SigmaTables.axes_exist g
  have y := SigmaSharp.walk s d g h (fun j p => (n j p).1) (fun j p => (n j p).2) f
  have a := n 0 (by decide)
  have b := n 1 (by decide)
  have c := n 2 (by decide)
  exact ⟨a.1,a.2,fun _ => survive y d a.1 a.2 b.1 b.2 c.1 c.2⟩

lemma modest (l : Tendsto N u atTop) {e : ℕ}
    (v : ∀ᶠ i in u,x i ≤ base (N i)^e) :
    variableAt u x∈small (rate_top l) := by
  apply mk_mem_bddHeight.mpr
  refine ⟨(e:ℝ),?_⟩
  filter_upwards [v,l.eventually (eventually_gt_atTop 0)] with i h j
  have b : base (N i) ≤ N i :=
    (Nat.le_self_pow (by decide : 944≠0) _).trans (SigmaCertificates.lower _)
  have k := h.trans (Nat.pow_le_pow_left b e)
  change height (x i:ℚ) ≤ (e:ℝ)*log (N i)
  rw [←Real.log_pow,←Nat.cast_pow]
  by_cases r : x i=0
  · rw [r,Nat.cast_zero,height_zero]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_pow e _ j)
  rw [log_nat r]
  exact Real.log_le_log (by positivity) (by exact_mod_cast k)

#print axioms room
#print axioms modest
end
end SigmaPlaneDet
