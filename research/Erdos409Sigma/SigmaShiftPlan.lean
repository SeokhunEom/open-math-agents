import SigmaShiftNear

/-! One good row for each fixed logarithmic tolerance. -/

namespace SigmaShift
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}

structure Plan (x : U u) (Y : I → A p l) (d : ℕ) where
  j : ℕ → ℕ → ℕ
  f : ℕ → I → U u
  ok : ∀ m,Good x Y (j m) (f m)
  indep : LinearIndependent (K p l) (line Y)
  bound : ∀ m,∀ᶠ i in u,p^j m i ≤ N i^d
  best : ∀ m,∀ b g,Good x Y b g → Close p u N b (j m) (m*2)

theorem plan (h : x∈A p l) (v : LinearIndependent (K p l) (line Y))
    (b : ∀ j f,Good x Y j f → ∀ᶠ i in u,p^j i ≤ N i^d) : Nonempty (Plan x Y d) := by
  let S j := ∃ f,Good x Y j f
  have s : S 0 := ⟨0,initial h Y⟩
  have t (j) (r : S j) := r.elim (b j)
  choose j g w using fun m : ℕ => near l S s t (m*2)
  choose f k using g
  exact ⟨⟨j,f,k,v,fun m => b _ _ (k m),fun m j f r => w m j ⟨f,r⟩⟩⟩

lemma upgrade {q m : ℕ} (h : Close p u N j k m) (s : q≤ m) :
    Close p u N j k q := by
  filter_upwards [h] with i t
  exact (Nat.pow_le_pow_right
    (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) s).trans t

#print axioms plan
#print axioms upgrade
end
end SigmaShift
