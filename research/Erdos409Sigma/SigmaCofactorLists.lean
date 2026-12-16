import SigmaCofactorRare

/-! Exclude sublinear lists while restricting to an unbounded sequence of exponents. -/

namespace SigmaCofactor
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
open SigmaGenericPair (pair atPoint column evaluate)
open SigmaLookup (Short Small)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
open Polynomial
variable {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {c : ℕ → J} {h k m n : ℕ}
open SigmaTables (Broad atIndex input)
open SigmaSieve (Chain)
open SigmaOrbit (boundedHeight)
variable {A Q : ℕ → ℕ → ℕ} {j : ℕ}

def RareList (V : ℕ → Finset I) :=
  ∃ d : ℕ,∀ᶠ n in atTop,(V n).card^(d+1) ≤ n^d

lemma rare_empty : RareList (fun _ => (∅ : Finset I)) :=
  ⟨0,.of_forall (by simp)⟩

lemma RareList.union {V W : ℕ → Finset I} (a : RareList V) (b : RareList W) :
    RareList (fun n => V n ∪ W n) := by
  obtain ⟨d,p⟩ := a
  obtain ⟨e,q⟩ := b
  let k := d+e+1
  refine ⟨2*k-1,?_⟩
  filter_upwards [p,q,eventually_gt_atTop 0,eventually_ge_atTop (2^(2*k))] with n hn v r m
  have h := SigmaPrefixList.relax (m:=d+1) (k:=k) r (by dsimp [k];omega) hn (by omega)
  have j := SigmaPrefixList.relax (m:=e+1) (k:=k) r (by dsimp [k];omega) v (by omega)
  rw [Nat.sub_add_cancel (show 1≤2*k by dsimp [k];omega)]
  exact SigmaPrefixList.double h j (by dsimp [k];omega) m

def avoidFilter (N d : ℕ → ℕ) (f : ℕ → I) (X : Set ℕ) : Filter ℕ where
  sets := {Y | ∃ (D : ℕ) (V : ℕ → Finset I),RareList V ∧
    ∀ i∈X,D≤d i → f i∉V (N i) → i∈Y}
  univ_sets := ⟨0,_,rare_empty,fun _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro Y Z ⟨D,V,h,q⟩ b
    exact ⟨D,V,h,fun i p m k => b (q i p m k)⟩
  inter_sets := by
    rintro Y Z ⟨D,V,h,q⟩ ⟨E,W,w,t⟩
    exact ⟨max D E,_,h.union w,fun i p m k =>
      ⟨q i p (le_of_max_le_left m) (fun a => k (mem_union_left _ a)),
       t i p (le_of_max_le_right m) (fun a => k (mem_union_right _ a))⟩⟩

#print axioms RareList.union
#print axioms avoidFilter
end
end SigmaCofactor
