import SigmaSurfaceRankRecord

/-! The extended record has a common covering flat of dimension at most nineteen. -/

namespace SigmaSurfaceRank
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
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}
open SigmaProjection (Slopes tuple)
open SigmaSurfaceDegree (array layers Index)
variable {k₀ : Fin 18} {j₀ : Bool}
open SigmaFrame (firstTwo three)
open SigmaCofactor (shift forward)
open SigmaLabels (Known scalars le_tables)
variable {F : Subfield (U u)} {j : ℕ}
open SigmaStateRules (onForm defined_over count cost many asState add_errors entries_eq margin)

def points (m : ℕ) (a q : ℕ → ℕ) := fun i => (record m a q i:ℚ)

theorem identify (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) (m+3) (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j ≤ m+2,narrow u N A T j)
    (k : Small u N plain c) {p : ℕ → SigmaStateRules.Form} (a : Known u N c p)
    (e : ∀ᶠ i in u,onForm d (p i) (A i 0) (T i 0) (T i 1)) :
    ∃ V : ℕ → Flat (Key m),Known u N c V ∧
      ∀ᶠ i in u,finrank ℚ (V i) ≤ 19 ∧ points m (A i) (T i) ∈ V i := by
  have t : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i) :=
    s.mono fun _ w => ⟨fun j _ => w.1 j (by omega),fun j _ => w.2 j (by omega)⟩
  have y : ∀ j≤2,narrow u N A T j := fun j _ => n j (by omega)
  obtain ⟨P,Q,g⟩ := SigmaPlace.window l ((SigmaRecover.district t y l).mono
    fun _ r => SigmaBranch.first r) b
  have j := defined_over g k a (y 0 (by decide)).1 (y 0 (by decide)).2 (y 1 (by decide)).2 e
  have w := SigmaSharp.independent l t b (j:=0) (by decide) (y _ (by decide))
  refine specialize (v:=fun i => record m (A i) (T i)) k w
    (embedded l (le_tables k) SigmaLabels.closed s b n j) ?_ (bound l t b y)
  intro i
  refine ⟨?_,_,short l n i,rfl⟩
  have a₀ := g.next
  unfold belongs SigmaTables.Surface at a₀ ⊢
  rw [SigmaTwoPartials.range] at a₀ ⊢
  exact embedded l le_rfl (fun _ h => by obtain ⟨t,rfl⟩ := SigmaTables.from_alg h;exact t.property) s b n (mem_acl.mp a₀) i

#print axioms identify
end
end SigmaSurfaceRank
