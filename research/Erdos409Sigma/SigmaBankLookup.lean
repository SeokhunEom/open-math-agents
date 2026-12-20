import SigmaBankUnion
import SigmaBankBatch

/-! A single subpower family of charts forces linear dependence after one short lookup. -/

namespace SigmaBank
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
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaRewind (Series Center Middle)
variable {s : Series u N}
open SigmaTurning (Frame total)
open SigmaRigidPaths (Matches)
variable {h : ℕ} {L : Finset (ℕ → Frame)} {T Y : ℕ → ℕ} {K : ℕ → ℕ}
open SigmaLinear (Plane Family Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
open SigmaCertificates (Constraint)
variable {I J : Type} {z : ℕ → I → ℕ} {c₀ : I → ℕ → Prop} {d₀ : ℕ}

lemma price (k C n t : ℕ) (h : t^(2*rootIndex 2 k)≤n)
    (q : C^(2*rootIndex 2 k)≤n) : t*C≤root k n := by
  apply (Nat.le_nthRoot_iff (index_pos 2 k).ne').mpr
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm (rootIndex 2 k),mul_pow,sq n]
  exact Nat.mul_le_mul h q

variable {C D : ℕ}

theorem lookup (l : Tendsto N u atTop) (k : ℕ) (f : ℕ → Label)
    (e : Small u N plain f) (d : ∀ᶠ i in u,Valid k C D (N i) (f i))
    (y : ℕ → Fin (limit 2 k 5) → ℤ)
    (g : ∀ᶠ i in u,Box (N i^5) (y i) ∧ GoodAt (f i).1 (f i).2 (y i)) :
    ∃ j : ℕ → Plane (Fin (limit 2 k 5)),Short k u N j ∧
      ¬LinearIndependent (SigmaLookup.lookup l j) (fun t => liftQ u (fun i => (y i t:ℚ))) := by
  obtain ⟨W,b,w⟩ := e (2*rootIndex 2 k)
  let r := C^2*D^Fintype.card (Fin (limit 2 k 5))
  obtain ⟨m,h⟩ := eventually_atTop.mp (b.and
    (((top k).eventually (eventually_gt_atTop 1)).and
    (((top k).eventually (eventually_ge_atTop (2*limit 2 k 5))).and
    (((top k).eventually (eventually_ge_atTop C)).and
    (eventually_ge_atTop (r^(2*rootIndex 2 k)))))))
  choose! S a t using fun n (v : m≤n) =>
    SigmaBank.union (I:=Fin (limit 2 k 5)) (D:=D) (h n v).2.1 (h n v).2.2.1
      (h n v).2.2.2.1 (W n ()) (price k r n _ ((h n v).1 ()) (h n v).2.2.2.2)
  apply SigmaLookup.from_cover (S:=S) l (eventually_atTop.mpr ⟨m,a⟩) (fun i => rational (y i))
  filter_upwards [d,g,w,l.eventually (eventually_ge_atTop m)] with i v q x z
  exact t _ z _ x v _ q.1 q.2

#print axioms price
#print axioms lookup
end
end SigmaBank
