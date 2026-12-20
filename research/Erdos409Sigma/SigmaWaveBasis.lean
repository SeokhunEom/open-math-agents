import SigmaWaveTrim

/-! Choose an actual finite subfamily spanning all observations, linearly independent over the full lookup field. -/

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

def Linear (l : Tendsto M u atTop) (L : ℕ → ℕ) (S : Set (U u)) :=
  ∃ (R : ℕ → ℕ) (a : Level u M L R) (D : Set (U u)),D.Finite ∧ D⊆S ∧
    LinearIndependent (lookup l L) (Subtype.val : D → U u) ∧
    S⊆(Submodule.span (constants (a.top l)) D : Set (U u))

theorem linear (l : Tendsto M u atTop) (a : Level u M L R) (g : T.Finite)
    (t : ∀ y∈T,Natural u R y) (b : ∀ y∈S,Natural u R y)
    (h : S⊆(cl ((lookup l L : Set (U u)) ∪ T) : Set (U u))) : Linear l L S := by
  let r := a.top l
  have w : S⊆locus r T := fun x j => a.locus l t (b x j) (h j)
  obtain ⟨k,e⟩ := SigmaPin.robust r g t
  obtain ⟨D,m,s,p⟩ := exists_linearIndependent (constants r) S
  let P := Submodule.span (constants r) (locus r T)
  have : FiniteDimensional (constants r) P := SigmaBox.finite_locus r g t (SigmaPin.preserve e)
  let f : D → P := fun x => ⟨x.val,Submodule.subset_span (w (m x.property))⟩
  have li : LinearIndependent (constants r) f := LinearIndependent.of_comp P.subtype p
  refine ⟨R,a,D,li.finite,m,?_,?_⟩
  · change LinearIndependent (lookup l L).toSubfield (Subtype.val : D → U u)
    rw [a.tables l]
    exact SigmaShortRank.promote r (fun i => (b _ (m i.property)).bounded r) p
  change S⊆(Submodule.span (constants r) D : Set (U u))
  rw [s]
  exact Submodule.subset_span

#print axioms Linear
#print axioms linear
end
end SigmaWave
