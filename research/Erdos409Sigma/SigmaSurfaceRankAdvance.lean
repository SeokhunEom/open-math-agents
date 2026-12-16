import SigmaSurfaceRankExchange

/-! A four-transition window advances the algebraicity condition with no new coefficients. -/

namespace SigmaSurfaceRank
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
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}
open SigmaProjection (Slopes tuple)
open SigmaSurfaceDegree (array layers Index)
variable {k₀ : Fin 18} {j₀ : Bool}
open SigmaFrame (firstTwo three)
open SigmaCofactor (shift forward)
open SigmaLabels (Known scalars le_tables)
variable {F : Subfield (U u)} {j : ℕ}

lemma advance (l : Tendsto N u atTop) (h : F≤constants l)
    (cl : ∀ x : U u,IsAlgebraic F x → x∈F)
    (s : ∀ᶠ i in u,Chain (N i) 4 (A i) (T i)) (d : Broad u N (start T A 0))
    (n : ∀ j≤3,narrow u N A T j)
    (v : IsAlgebraic (firstTwo F (atIndex A 0) (atIndex T 0)) (variableAt u (atIndex T 1))) :
    (firstTwo F (atIndex A 1) (atIndex T 1)).acl =
      (firstTwo F (atIndex A 0) (atIndex T 0)).acl ∧
    IsAlgebraic (firstTwo F (atIndex A 1) (atIndex T 1)) (variableAt u (atIndex T 2)) := by
  have t : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i) :=
    s.mono fun _ w => ⟨fun j _ => w.1 j (by omega),fun j _ => w.2 j (by omega)⟩
  have g := SigmaSharp.independent l t d (j:=1) (by decide) (n _ (by decide))
  obtain ⟨P,Q,f⟩ := SigmaPlace.window l ((SigmaRecover.district t (fun j _ => n j (by omega)) l).mono
    fun _ y => SigmaBranch.first y) d
  have p := exchange (x:=pair u (atIndex A 0) (atIndex T 0)) (restrict_pair h g)
  rw [SigmaTwoPartials.range,SigmaTwoPartials.range] at p
  have b : variableAt u (atIndex A 1) ∈ (firstTwo F (atIndex A 0) (atIndex T 0)).acl := by
    rw [(eq_div_iff (pow_ne_zero 2 (SigmaPlace.prime_nz f.prime))).mpr
      (eq_sub_of_add_eq (SigmaBracketBound.step f.step))]
    have a : variableAt u (atIndex A 0)∈(firstTwo F (atIndex A 0) (atIndex T 0)).acl :=
      le_acl _ (subset_adjoin _ _ (by simp))
    have q : variableAt u (atIndex T 0)∈(firstTwo F (atIndex A 0) (atIndex T 0)).acl :=
      le_acl _ (subset_adjoin _ _ (by simp))
    exact div_mem (sub_mem (mul_mem (add_mem a (one_mem _))
      (add_mem (add_mem (pow_mem q _) q) (one_mem _))) (one_mem _)) (pow_mem (mem_acl.mpr v) _)
  have e : (firstTwo F (atIndex A 1) (atIndex T 1)).acl =
      (firstTwo F (atIndex A 0) (atIndex T 0)).acl :=
    p (by rintro (_|_);exact mem_acl.mpr v;exact b)
  refine ⟨e,mem_acl.mp ?_⟩
  rw [e]
  exact SigmaFrame.inside v (SigmaFrame.descend l h cl s d n v)

#print axioms advance
end
end SigmaSurfaceRank
