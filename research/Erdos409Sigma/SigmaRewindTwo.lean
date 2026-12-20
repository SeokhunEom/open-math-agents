import SigmaRewindTrack

/-! Any track with one dependent triple has arbitrarily long initial blocks lying on a single surface. -/

namespace SigmaRewind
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
variable {s : Series u N}

lemma three {F : Subfield (U u)} {x : Bool → U u} {y : Fin 3 → U u}
    (g : AlgebraicIndependent F y) (h : ∀ i,y i ∈ (adjoin F (Set.range x)).acl) : False := by
  have p : dSpan F (Set.range y) ≤ dSpan F (Set.range x) := by
    apply dSpan_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  simp only [dSpan,←Set.range_comp] at p
  have := Module.Finite.span_of_finite (U u) (Set.finite_range (D F (U u) ∘ x))
  have r := (Submodule.finrank_mono p).trans (finrank_range_le_card _)
  rw [finrank_span_eq_card (ai_iff_li_differential.mp g)] at r
  simp at r

lemma later (h : t.free v l) (a : v≤w) :
    t.free w l ∧ t.field w l≤t.field v l := by
  have e (n : ℕ) : t.free (v+n) l ∧ t.field (v+n) l≤t.field v l := by
    induction n with
    | zero => simpa using And.intro h (le_refl (t.field v l))
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      obtain ⟨b,c⟩ := t.next _ ih.1
      exact ⟨b,c.trans ih.2⟩
  simpa only [show v+((w-v).toNat:ℤ)=w by omega] using e (w-v).toNat

lemma two (n : ¬t.Full l) (d : ℕ) :
    ∃ v : ℤ,v+d<0 ∧ ∀ j : Fin (d+1),
      variableAt u (t.A (v+j.val))∈t.upper v l ∧ variableAt u (t.Q (v+j.val))∈t.upper v l := by
  unfold SigmaTrack3.Track.Full at n
  push Not at n
  obtain ⟨w,h⟩ := n
  let v := min 0 w - d - 1
  refine ⟨v,by dsimp [v];omega,fun j => ?_⟩
  have a := t.segment (v:=v) (w:=v+j.val) l (by omega)
    (fun i _ b e => h (later e (by dsimp [v] at b;omega)).1)
  exact ⟨SigmaFourthCap.enlarge (a (SigmaSharp.source_mem l _ _ true)),
    SigmaFourthCap.enlarge (a (SigmaSharp.source_mem l _ _ false))⟩

#print axioms three
#print axioms later
#print axioms two
end
end SigmaRewind
