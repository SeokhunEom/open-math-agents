import SigmaDoubleTwo
import SigmaPinnedWindows

/-! Avoiding all moving lists of equations gives algebraic independence after a short label. -/

namespace SigmaCofactor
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
open SigmaGenericPair (pair atPoint column evaluate)
open SigmaLookup (Short Small)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
open Polynomial
variable {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {c : ℕ → J} {h k m n : ℕ}

lemma combine (h : Short (k*2) u N c) {x : ℕ → I} (b : Small u N c x) :
    Short k u N x := by
  obtain ⟨C,f,s⟩ := h
  obtain ⟨B,g,t⟩ := b (k*2)
  refine ⟨fun m => (C m).biUnion (B m),?_,?_⟩
  · filter_upwards [f,g] with m e r
    rcases (C m).eq_empty_or_nonempty with y|y
    · by_cases a : k=0
      · simpa [a] using e
      simp [y,zero_pow a]
    obtain ⟨j,_,w⟩ := (C m).exists_max_image (fun i => (B m i).card) y
    have u1 := card_biUnion_le_card_mul (C m) (B m) (B m j).card w
    apply (Nat.pow_le_pow_left u1 k).trans
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul,mul_pow,pow_two m]
    exact Nat.mul_le_mul e (r j)
  filter_upwards [s,t] with i a d using mem_biUnion.mpr ⟨c i,a,d⟩


def Away (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) (k : ℕ) :=
  ∀ (n : ℕ) (D : ℕ → Finset (Polynomial (ℤ[X]))),
    (∀ᶠ m in atTop,(D m).card^k ≤ m) → (∀ m,∀ P∈D m,Bidegree n P) →
    ∀ᶠ i in u, ¬OnAny (D (N i)) (q i) (a i)

theorem columns (l : Tendsto N u atTop) (o : Away u N q a k)
    (s : Short (k*2) u N c) (n : ℕ) :
    LinearIndependent (lookup l c) (column (n := n) u q a) := by
  rw [Fintype.linearIndependent_iff]
  intro v e t
  by_contra h
  have ne : (v t : U u)≠0 := fun eq => h (Subtype.ext eq)
  let w := fun i j => (v j : U u).rep i
  have sm : Small u N c w := tuple (fun j => mem_lookup.mp (v j).property)
  have nw : ∀ᶠ i in u,w i≠0 := by
    have hv : liftQ u (v t : U u).rep≠0 := by rwa [liftQ,mk_rep]
    filter_upwards [mk_ne_zero.mp hv] with i hi
    exact fun he => hi (congrFun he t)
  obtain ⟨S,p,g⟩ := combine s sm
  let D := fun m => ((S m).filter (·≠0)).image eqn
  have d : ∀ᶠ m in atTop,(D m).card^k ≤ m := by
    filter_upwards [p] with m j
    exact (Nat.pow_le_pow_left (card_image_le.trans (card_filter_le _ _)) _).trans j
  have b : ∀ m,∀ P∈D m,Bidegree (n+1) P := by
    intro m P u
    obtain ⟨a,v,rfl⟩ := mem_image.mp u
    exact eqn_bi (mem_filter.mp v).2
  have f : ∀ᶠ i in u,atPoint (w i) (q i,a i)≠0 := by
    filter_upwards [o _ D d b,nw,g] with i r z t'
    exact fun j => r ⟨eqn (w i),mem_image.mpr ⟨_,mem_filter.mpr ⟨t',z⟩,rfl⟩,
      SigmaLong.zero j⟩
  apply (mk_ne_zero.mpr f)
  exact (evaluate v q a).symm.trans e

theorem generic (l : Tendsto N u atTop) (d : Away u N q a k) :
    Generic l (k*2) (pair u q a) := by
  intro J c s
  rw [IntermediateField.ai_iff_li_monomials,linearIndependent_iff_finset_linearIndependent]
  intro t
  let n := t.sup (fun e => max (e true) (e false))+1
  have lt (e : t) : max (e.val true) (e.val false)< n :=
    Nat.lt_succ_of_le (le_sup (f := fun w => max (w true) (w false)) e.property)
  let f : t → Fin n × Fin n := fun e =>
    (⟨e.val true,lt_of_le_of_lt (le_max_left ..) (lt e)⟩,
     ⟨e.val false,lt_of_le_of_lt (le_max_right ..) (lt e)⟩)
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext i
    cases i
    · exact congrArg (fun z : Fin n × Fin n => z.2.val) h
    · exact congrArg (fun z : Fin n × Fin n => z.1.val) h
  convert (columns l d s n).comp f inj using 1
  funext m
  rw [Function.comp_apply,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  rfl

#print axioms combine
#print axioms columns
#print axioms generic
end
end SigmaCofactor
