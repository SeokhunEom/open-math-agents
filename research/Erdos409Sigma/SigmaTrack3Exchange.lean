import SigmaTrack3Track

/-! The three-dimensional chart persists when the independent triple shifts. -/

namespace SigmaTrack3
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
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaPlace (prime_nz place table_mem)
open SigmaTables (ringAt)
variable (t : Track u N) (v : ℤ)

variable {F : Subfield (U u)}

lemma exchange {x y : Fin 3 → U u}
    (g : AlgebraicIndependent F y) (h : ∀ i,y i ∈ (adjoin F (Set.range x)).acl) :
    (adjoin F (Set.range y)).acl = (adjoin F (Set.range x)).acl := by
  have p : dSpan F (Set.range y) ≤ dSpan F (Set.range x) := by
    apply dSpan_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have w : dSpan F (Set.range y) = dSpan F (Set.range x) := by
    simp only [dSpan,←Set.range_comp] at p ⊢
    have := Module.Finite.span_of_finite (U u) (Set.finite_range (D F (U u) ∘ x))
    apply Submodule.eq_of_le_of_finrank_le p
    rw [finrank_span_eq_card (ai_iff_li_differential.mp g)]
    exact finrank_range_le_card _
  ext z
  rw [←mem_dSpan,w,mem_dSpan]

abbrev Track.triad := coords u (triple (t.A v) (t.Q v) (t.Q (v+1)))

abbrev Track.field (l : Tendsto N u atTop) :=
  space l (t.A v) (t.Q v) (t.Q (v+1))

lemma Track.next (g : t.free v l) :
    t.free (v+1) l ∧ t.field (v+1) l ≤ t.field v l := by
  have s := SigmaTripleStep.next (t.run v 3) (t.pairs v) (by decide : 0+3≤3)
    (t.limited v) (t.start v l g)
  simpa only [Track.field,Track.free,Independent,SigmaTripleStep.chart,indexed,Nat.cast_zero,Nat.cast_one,
    Nat.cast_add,add_zero,zero_add,add_assoc] using! s

lemma Track.exchange (g : t.free v l) :
    t.field (v+1) l = t.field v l :=
  SigmaTrack3.exchange (x:=t.triad v) (y:=t.triad (v+1)) (t.next v g).1
    (fun i => (t.next v g).2 (le_acl _ (subset_adjoin _ _ ⟨i,rfl⟩)))

#print axioms exchange
#print axioms Track.next
#print axioms Track.exchange
end
end SigmaTrack3
