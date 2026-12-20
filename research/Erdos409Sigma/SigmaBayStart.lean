import SigmaBayTransfer

/-! Transfer the broad parameter, listed polynomial and algebraic line to the working cutoff. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaFoam (Start Trace)
open SigmaOrbit (boundedHeight)
open SigmaGale (AtMost)
open SigmaDune (Seed)
open SigmaDenominators (nat_mem)
open Polynomial
open Real (log)
variable {J : ℕ → ℤ[X]} {C : ℕ → ℤ}
open SigmaTables (constants constantField)
open SigmaGenericPair (variableAt)
open SigmaFoam (path_small family_int)

lemma line_eq (l : Tendsto V u atTop) (c : Close u V W) (a : ℕ → ℕ) :
    SigmaDune.base l a=SigmaDune.base c.top a := by
  have eq : constantField l=constantField c.top := by
    ext t
    change t∈constants l ↔ t∈constants c.top
    rw [c.fields l]
  unfold SigmaDune.base
  rw [eq]

lemma start_close (s : Sample u x V H K p) (v : Start s.top (origin x p) 5 a J)
    (c : Close u V W) : Start c.top (origin x p) 5 a J := by
  refine ⟨⟨v.seed.pos,close_size s.top c v.seed.pos v.seed.size,?_⟩,
    changeList s.top c.ge c.back v.small,v.deg,v.value⟩
  refine SigmaGaps.broad s.full c.cost c.top c.le v.small v.value ?_
  intro i j h k e w r
  rw [w,r] at h
  exact s.inject i j e (s.chain.inc.injective (Nat.cast_injective (h.symm.trans k)))

#print axioms line_eq
#print axioms start_close
end
end SigmaBay
