import SigmaWaveBase

/-! When the inputs and the output have bounded height, unbounded coefficients can be removed from the algebraic dependence. -/

namespace SigmaWave
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain constants)
open SigmaLookup (lookup Short Small mem_lookup)
open SigmaGenericPair (variableAt)
open SigmaWidePath (Tables)
variable {u : Ultrafilter ℕ} {M L R : ℕ → ℕ} {l : Tendsto M u atTop}
variable {X : Type} {f : ℕ → X} {k : ℕ} {C : ℕ → Finset ℕ} {j n : ℕ}
variable {r : Tendsto R u atTop}
open IntermediateField
open OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl field)
open SigmaLookup (rate_top)
open SigmaBox (Natural locus)
variable {T S : Set (U u)} {x : U u} {I : Type} {z : I → U u}

theorem trim (l : Tendsto M u atTop) (t : ∀ a∈T,a∈small (rate_top l))
    (b : x∈small (rate_top l)) (h : x∈cl ((Tables l : Set (U u)) ∪ T)) : x∈field l T := by
  obtain ⟨S,e,a,g⟩ := exists_basis_subset (constants l) T
  have k : x∈(adjoin (Tables l) S).acl := base.mpr (replace l (S:=S) g h)
  by_contra o
  have m : Transcendental (adjoin (constants l) S) x := fun p =>
    o (acl_mono (adjoin.mono _ _ _ e) (mem_acl.mpr p))
  let z := (Subtype.val : S → U u)
  have f : Set.range z=S := Subtype.range_coe
  rw [←f] at m k
  exact transcendence l (z:=z) (fun i => t _ (e i.property)) a b m (mem_acl.mp k)

theorem Level.locus (a : Level u M L R) (l : Tendsto M u atTop)
    (t : ∀ y∈T,Natural u R y) (b : Natural u R x)
    (h : x∈cl ((lookup l L : Set (U u)) ∪ T)) : x∈SigmaBox.locus (a.top l) T := by
  refine ⟨trim (a.top l) (fun y j => (t y j).bounded (a.top l)) (b.bounded (a.top l)) ?_,b⟩
  rw [←a.tables l]
  exact h

#print axioms trim
#print axioms Level.locus
end
end SigmaWave
