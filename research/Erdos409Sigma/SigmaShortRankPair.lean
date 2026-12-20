import SigmaTrack3Types

/-! Combine two power-bounded labels and enlarge both lookup fields. -/

namespace SigmaShortRank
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
open SigmaLinear hiding rational
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
variable {I J T B : Type} {c : ℕ → J} {b : ℕ → B} {d k m r : ℕ}
variable {z : T → U u} {x : I → U u} {S : Set (U u)}

abbrev pool (l : Tendsto N u atTop) (c : ℕ → J) : Subfield (U u) :=
  (lookup l c).toSubfield

abbrev both (c : ℕ → J) (b : ℕ → B) (i : ℕ) := (c i,b i)

lemma short_pair (h : Short (2*k) u N c) (e : Short (2*k) u N b) :
    Short k u N (both c b) := by
  obtain ⟨C,v,w⟩ := h
  obtain ⟨B,y,z⟩ := e
  refine ⟨fun n => C n ×ˢ B n,?_,(w.and z).mono fun _ i => mem_product.mpr i⟩
  filter_upwards [v,y] with n p q
  rw [card_product]
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm k 2,mul_pow,sq n]
  exact Nat.mul_le_mul p q

lemma pool_le (l : Tendsto N u atTop) (f : B → J) (e : ∀ i,c i=f (b i)) :
    pool l c ≤ pool l b := by
  intro x h
  change Small u N b x.rep
  intro k
  change Small u N c x.rep at h
  obtain ⟨V,w,t⟩ := h k
  refine ⟨fun n j => V n (f j),w.mono fun _ s j => s _,?_⟩
  filter_upwards [t] with i hi
  rwa [←e]

#print axioms short_pair
#print axioms pool_le
end
end SigmaShortRank
