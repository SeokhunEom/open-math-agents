import SigmaOrbitBox

/-! The regular elements below either of two height cutoffs generate finite-dimensional spaces. -/

namespace SigmaOrbit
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
open SigmaBracketBound SigmaJacobianPlane
open SigmaThreeMin (Step)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {P Q : Partial l} {x y c : U u} {S T : Set (U u)} {I J : Type} {k m : ℕ}
variable {z : Bool → U u} {A : Set (U u)} {G H : ℕ → ℝ}

def boundedHeight (l : Tendsto N u atTop) (H : ℕ → ℝ) (x : U u) :=
  x∈regular l ∧ Tiny u (rate N) (fun i => height (x.rep i)-H i)

def piece (l : Tendsto N u atTop) (H : ℕ → ℝ) (A : Set (U u)) :=
  {x | x∈fieldAt A ∧ boundedHeight l H x}

lemma boundedHeight_mono (w : ∀ᶠ i in u,G i≤H i) (e : boundedHeight l G x) : boundedHeight l H x :=
  ⟨e.1,e.2.mono (w.mono fun _ k => sub_le_sub_left k _)⟩

lemma finite_piece (g : Generic l k z) (f : A.Finite)
    (i : A ⊆ (Base l : Set (U u)) ∪ Set.range z)
    (h : ∀ᶠ i in u,H i≤ m*rate N i) :
    FiniteDimensional (Base l) (Submodule.span (Base l) (piece l H A)) := by
  have : FiniteDimensional (U u) (dSpan ℚ A) :=
    Module.Finite.span_of_finite _ (f.image _)
  refine SigmaLookup.finite_span (W := dSpan ℚ A) g (Nat.succ_pos m) _
    (fun x hx => mem_dSpan.mpr hx.1) (fun _ hx => within i hx.1) ?_
  intro I _ x e
  exact box l x (fun j => (e j).2.1)
    (fun j => (boundedHeight_mono (H:=fun i => m*rate N i) h (e j).2).2)

lemma one_boundedHeight (l : Tendsto N u atTop) : boundedHeight l (rate N) 1 := by
  refine ⟨one_mem _,?_⟩
  change fits u N 1
  have h := nat_fits (x:=fun _ => 1) l (.of_forall fun _ => Nat.one_pos)
    zero_lt_one (by
      filter_upwards [l.eventually (eventually_ge_atTop 1)] with i hi
      simp only [Nat.cast_one,one_mul]
      exact_mod_cast hi)
  simpa only [Nat.cast_one,show (fun _ : ℕ => (1:ℚ))=1 from rfl,map_one] using h

#print axioms boundedHeight_mono
#print axioms finite_piece
#print axioms one_boundedHeight
end
end SigmaOrbit
