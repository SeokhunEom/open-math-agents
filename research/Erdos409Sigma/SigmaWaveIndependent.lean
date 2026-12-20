import SigmaWaveTables

/-! Every bounded algebraically independent family stays independent after adjoining unbounded table entries. -/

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

lemma independent (l : Tendsto M u atTop) (b : ∀ i,z i∈small (rate_top l))
    (h : AlgebraicIndependent (constants l) z) : AlgebraicIndependent (Tables l) z := by
  rw [ai_iff_li_monomials] at h ⊢
  refine SigmaShortRank.promote l ?_ h
  intro t
  change (t.prod fun i j => z i^j)∈small (rate_top l)
  exact prod_mem fun i _ => pow_mem (b i) _

lemma transcendence (l : Tendsto M u atTop) (b : ∀ i,z i∈small (rate_top l))
    (a : AlgebraicIndependent (constants l) z) (g : x∈small (rate_top l))
    (e : Transcendental (adjoin (constants l) (Set.range z)) x) :
    Transcendental (adjoin (Tables l) (Set.range z)) x := by
  have h : AlgebraicIndependent (constants l) (Sum.elim z (fun _ : Unit => x)) :=
    ai_sum_iff.mpr ⟨a,algebraicIndependent_unique_type_iff.mpr e⟩
  have v := independent l (z:=Sum.elim z (fun _ : Unit => x))
    (fun i => by cases i with | inl j => exact b j | inr j => exact g) h
  exact algebraicIndependent_unique_type_iff.mp (ai_sum_iff.mp v).2

#print axioms independent
#print axioms transcendence
end
end SigmaWave
