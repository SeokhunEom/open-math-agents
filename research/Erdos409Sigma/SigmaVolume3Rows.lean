import SigmaVolume3Accounts
import SigmaVolume3Axes

/-! Arbitrarily many independent triples over the shared parameters. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

open SigmaDouble (labels parameters nat_small along_map copiesAt)
variable {T : Set (U u)} {X : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample}

variable {e : Samples u v N a T k K t} {g : I → Choice t}

abbrev copy (g : I → Choice t) (a : ℕ → Fin 3 → ℕ) (v : Ultrafilter ℕ) (i : I) :=
  coords v (a ∘ index t (g i))

lemma Accounts.independent [Finite A] (p : Accounts e l s) (m : ℕ) :
    ∃ g : Fin m → Choice t,AlgebraicIndependent ℚ (vars (Z v s) (copy g a v)) := by
  obtain ⟨g,j⟩ := copiesAt e.growth s (fun n => a ∘ witness (t n))
    p.ai (fun i => (e.uniform i).sparse) m
  refine ⟨g,?_⟩
  let w := Equiv.sumComm A (Fin m × Fin 3)
  convert! j.comp w w.injective using 1
  funext y
  rcases y with y|⟨i,k⟩ <;> rfl

lemma small_vars (p : Accounts e l s) (b : ∀ᶠ i in u,∀ j,a i j<N i^6) (g : I → Choice t) :
    ∀ j,vars (Z v s) (copy g a v) j∈small (rate_top (e.top l)) := by
  rintro (j|⟨i,j⟩)
  · exact p.small _
  apply nat_small (k:=6) (e.top l) (a:=fun n => a (index t (g i) n) j)
  filter_upwards [(e.projects (g i)).eventually b] with n h
  rw [←e.scale (g i)]
  exact (h _).le

#print axioms Accounts.independent
#print axioms small_vars
end
end SigmaVolume3
