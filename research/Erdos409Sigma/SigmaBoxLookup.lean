import SigmaBoxUnion
import SigmaBoxBatch

/-! A short label selects a proper linear subspace containing all coordinates. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaLinear (Plane Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
variable {R S : ℕ → ℕ → Prop} {d₀ : ℕ} {w : ℕ → I → ℕ} {c₀ : I → ℕ → Prop}
variable {g₀ : ℕ}

lemma price (g₀ k C n t : ℕ) (h : t^(2*rootIndex g₀ k)≤ n)
    (q : C^(2*rootIndex g₀ k)≤ n) : t*C≤ root g₀ k n := by
  apply (Nat.le_nthRoot_iff (index_pos g₀ k).ne').mpr
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm (rootIndex g₀ k),mul_pow,sq n]
  exact Nat.mul_le_mul h q

variable {C D : ℕ}

theorem lookup (l : Tendsto N u atTop) (k : ℕ) (f : ℕ → (Label g₀))
    (e : Small u N plain f) (d : ∀ᶠ i in u,Valid g₀ k C D (N i) (f i))
    (y : ℕ → Fin (limit g₀ k 5) → ℤ)
    (g : ∀ᶠ i in u,Box (N i^5) (y i) ∧ GoodAt (f i).1 (f i).2 (y i)) :
    ∃ j : ℕ → Plane (Fin (limit g₀ k 5)),Short k u N j ∧
      ¬LinearIndependent (SigmaLookup.lookup l j) (fun t => liftQ u (fun i => (y i t:ℚ))) := by
  obtain ⟨W,b,w⟩ := e (2*rootIndex g₀ k)
  let r := C^g₀*D^Fintype.card (Fin (limit g₀ k 5))
  obtain ⟨m,h⟩ := eventually_atTop.mp (b.and
    (((top g₀ k).eventually (eventually_gt_atTop 1)).and
    (((top g₀ k).eventually (eventually_ge_atTop (2*limit g₀ k 5))).and
    (((top g₀ k).eventually (eventually_ge_atTop C)).and
    (eventually_ge_atTop (r^(2*rootIndex g₀ k)))))))
  choose! S a t using fun n (v : m≤ n) =>
    SigmaBox.union (I:=Fin (limit g₀ k 5)) (D:=D) (h n v).2.1 (h n v).2.2.1
      (h n v).2.2.2.1 (W n ()) (price g₀ k r n _ ((h n v).1 ()) (h n v).2.2.2.2)
  apply SigmaLookup.from_cover (S:=S) l (eventually_atTop.mpr ⟨m,a⟩) (fun i => rational (y i))
  filter_upwards [d,g,w,l.eventually (eventually_ge_atTop m)] with i v q x z
  exact t _ z _ x v _ q.1 q.2

#print axioms price
#print axioms lookup
end
end SigmaBox
