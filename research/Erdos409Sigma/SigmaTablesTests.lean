import SigmaTablesEscape

/-! A height or denominator violation for two algebraic functions of the current pair and finitely many moving coefficients. -/

namespace SigmaTables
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
open SigmaBracketBound (fieldAt finite_mem base_iff alg_deriv)
open SigmaJacobianPlane
open SigmaGenericPair (pair)
open SigmaOrbit (boundedHeight piece)
open SigmaThreeMin (Step)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y c s : U u} {S T A : Set (U u)} {k m : ℕ}
variable {z : Bool → U u} {H : ℕ → ℝ}
variable {P Q : Partial l}

lemma finite_piece (g : Generic l k z) (f : A.Finite)
    (i : A ⊆ (constants l : Set (U u)) ∪ Set.range z)
    (h : ∀ᶠ i in u,H i≤ m*rate N i) :
    FiniteDimensional (constants l) (Submodule.span (constants l) (piece l H A)) := by
  have : FiniteDimensional (U u) (dSpan ℚ A) :=
    Module.Finite.span_of_finite _ (f.image _)
  refine SigmaTables.finite_span (W := dSpan ℚ A) g (Nat.succ_pos m) _
    (fun x hx => mem_dSpan.mpr hx.1) (fun _ hx => within i hx.1) ?_
  intro I _ x e
  exact SigmaOrbit.box l x (fun j => (e j).2.1)
    (fun j => (SigmaOrbit.boundedHeight_mono (H:=fun i => m*rate N i) h (e j).2).2)


theorem tests
    (da : ¬ Small u N plain a) (dr : ¬ Small u N plain r)
    (e : ∀ᶠ i in u, Step (N i) (q i) (a i) (r i) (b i))
    (g : Generic l k (pair u a q)) (ax : axes P Q (pair u a q))
    (com : Function.Commute P Q)
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mb : boundedHeight l (rate N) (variableAt u b))
    (mq : boundedHeight l H (variableAt u q))
    (lo : ∀ᶠ i in u,rate N i≤H i) (hi : ∀ᶠ i in u,H i≤ m*rate N i)
    (f : A.Finite) (sub : Set.range (pair u a q) ⊆ A)
    (inc : A ⊆ (constants l : Set (U u)) ∪ Set.range (pair u a q))
    (al : variableAt u r∈fieldAt A) :
    ∃ B : ℕ → ℝ,(B=rate N ∨ B=H) ∧
      ∃ x∈piece l (rate N) A,∃ y∈piece l B A,
        ¬ boundedHeight l B (jac P Q (variableAt u r) x y) := by
  let S := piece l (rate N) A
  let T := piece l H A
  have u₁ : FiniteDimensional (constants l) (Submodule.span (constants l) S) :=
    finite_piece (m:=1) g f inc (.of_forall fun i => by simp)
  have u₂ := finite_piece g f inc hi
  have st : S ⊆ T := fun _ hu => ⟨hu.1,SigmaOrbit.boundedHeight_mono lo hu.2⟩
  have h (v) : pair u a q v∈fieldAt A := le_acl _ (subset_adjoin ℚ A (sub ⟨v,rfl⟩))
  have hb := SigmaBracketBound.cofactor (h false) (h true) al
    (large (x:=r) l (e.mono fun _ t => t.dst.lq.le)).1 (SigmaBracketBound.step e)
  rcases escape com da dr e u₁ u₂ st (fun _ j => j.2.1)
      ⟨one_mem _,SigmaOrbit.one_boundedHeight l⟩ ⟨h true,ma⟩ ⟨hb,mb⟩ ⟨h false,mq⟩
      (ax.norm _) with ⟨x,hx,y,hy,n⟩|⟨x,hx,y,hy,n⟩
  · exact ⟨_,Or.inl rfl,x,hx,y,hy,fun p => n ⟨ax.member inc al hx.1 hy.1,p⟩⟩
  exact ⟨_,Or.inr rfl,x,hx,y,hy,fun p => n ⟨ax.member inc al hx.1 hy.1,p⟩⟩

#print axioms finite_piece
#print axioms tests
end
end SigmaTables
