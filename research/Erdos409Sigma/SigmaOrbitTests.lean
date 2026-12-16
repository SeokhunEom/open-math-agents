import SigmaOrbitPieces

/-! Algebraic dependence of the next base forces a height or denominator violation for a normalized Jacobian. -/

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
open SigmaGenericPair (pair)

theorem tests
    (e : ∀ᶠ i in u, Step (N i) (q i) (a i) (r i) (b i))
    (g : Generic l k (pair u a q)) (ax : SigmaBracketBound.axes P Q (pair u a q))
    (com : Function.Commute P Q)
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mb : boundedHeight l (rate N) (variableAt u b))
    (mq : boundedHeight l H (variableAt u q))
    (lo : ∀ᶠ i in u,rate N i≤H i) (hi : ∀ᶠ i in u,H i≤ m*rate N i)
    (f : A.Finite) (sub : Set.range (pair u a q) ⊆ A)
    (inc : A ⊆ (Base l : Set (U u)) ∪ Set.range (pair u a q))
    (al : variableAt u r∈fieldAt A) :
    ∃ B : ℕ → ℝ,(B=rate N ∨ B=H) ∧
      ∃ x∈piece l (rate N) A,∃ y∈piece l B A,
        ¬ boundedHeight l B (jac P Q (variableAt u r) x y) := by
  let S := piece l (rate N) A
  let T := piece l H A
  have u₁ : FiniteDimensional (Base l) (Submodule.span (Base l) S) :=
    finite_piece (m:=1) g f inc (.of_forall fun i => by simp)
  have u₂ := finite_piece g f inc hi
  have st : S ⊆ T := fun _ hu => ⟨hu.1,boundedHeight_mono lo hu.2⟩
  have h (v) : pair u a q v∈fieldAt A := le_acl _ (subset_adjoin ℚ A (sub ⟨v,rfl⟩))
  have hb := SigmaBracketBound.cofactor (h false) (h true) al
    (large (x:=r) l (e.mono fun _ t => t.dst.lq.le)).1 (SigmaBracketBound.step e)
  rcases escape com e u₁ u₂ st (fun _ j => j.2.1)
      ⟨one_mem _,one_boundedHeight l⟩ ⟨h true,ma⟩ ⟨hb,mb⟩ ⟨h false,mq⟩
      (ax.norm _) with ⟨x,hx,y,hy,n⟩|⟨x,hx,y,hy,n⟩
  · exact ⟨_,Or.inl rfl,x,hx,y,hy,fun p => n ⟨ax.member inc al hx.1 hy.1,p⟩⟩
  exact ⟨_,Or.inr rfl,x,hx,y,hy,fun p => n ⟨ax.member inc al hx.1 hy.1,p⟩⟩

#print axioms tests
end
end SigmaOrbit
