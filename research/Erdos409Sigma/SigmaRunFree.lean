import SigmaRunLifts

/-! Pairs avoiding short lists of proper equations are algebraically independent over the field of negligible height. -/

namespace SigmaLong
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
open SigmaShift (Free)
open SigmaGenericPair (atPoint pair column)
open SigmaMoving (series col series_coeff series_deg series_at series_map monoValue)
open SigmaAtlas (Bidegree ZeroAt)
open SigmaFibres (rowQ rowA Proper)
open Polynomial
variable {n m h d k j i : ℕ}
variable {u : Ultrafilter ℕ} {q a N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaFibres (Occurs ProperAt)

abbrev limit := 912*110

def Outside (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) :=
  ∀ (n : ℕ) (D : ℕ → Finset (Polynomial (ℤ[X]))),
    (∀ᶠ m in atTop,(D m).card^limit ≤ m) → (∀ m,∀ P∈D m,Bidegree n P) →
    ∀ᶠ i in u, ¬ProperAt (D (N i)) (q i) (a i)

lemma cols (v : Fin n × Fin n → Base l) :
    Short limit u N (fun i j => (v j : U u).rep i) := by
  have s : Small u N (fun _ => ()) (fun i j => (v j : U u).rep i) :=
    tuple fun j => SigmaLookup.rational l _ (mem_little.mp (v j).property)
  obtain ⟨D,p,t⟩ := s limit
  exact ⟨fun i => D i (),p.mono (fun _ g => g ()),t⟩

lemma columns (l : Tendsto N u atTop) (x : ∀ᶠ i in u,N i≤q i) (y : ∀ᶠ i in u,N i≤a i)
    (o : Outside u N q a) (n : ℕ) :
    LinearIndependent (Base l) (column (n:=n) u q a) := by
  rw [Fintype.linearIndependent_iff]
  intro v e t
  by_contra h
  have ne : (v t : U u)≠0 := fun eq => h (Subtype.ext eq)
  let w := fun i j => (v j : U u).rep i
  have nw : ∀ᶠ i in u,w i≠0 := by
    have hv : liftQ u (v t : U u).rep≠0 := by rwa [liftQ,mk_rep]
    filter_upwards [mk_ne_zero.mp hv] with i hi
    exact fun he => hi (congrFun he t)
  obtain ⟨S,p,g⟩ := cols v
  let D := fun m => ((S m).filter (·≠0)).image eqn
  have c : ∀ᶠ m in atTop,(D m).card^limit ≤ m := by
    filter_upwards [p] with m j
    exact (Nat.pow_le_pow_left (card_image_le.trans (card_filter_le _ _)) _).trans j
  have b : ∀ m,∀ P∈D m,Bidegree (n+1) P := by
    intro m P u
    obtain ⟨a,v,rfl⟩ := mem_image.mp u
    exact eqn_bi (mem_filter.mp v).2
  have sx := single l x (fun i => v (i,t.2)) t.1 h
  have sy := single l y (fun i => v (t.1,i)) t.2 h
  have f : ∀ᶠ i in u,atPoint (w i) (q i,a i)≠0 := by
    filter_upwards [o _ D c b,nw,g,sx,sy] with i r z t' s₀ s₁
    exact fun j => r ⟨eqn (w i),mem_image.mpr ⟨_,mem_filter.mpr ⟨t',z⟩,rfl⟩,
      proper j t.1 t.2 s₀ s₁⟩
  exact (mk_ne_zero.mpr f) ((eval v q a).symm.trans e)

theorem free (l : Tendsto N u atTop) (x : ∀ᶠ i in u,N i≤q i) (y : ∀ᶠ i in u,N i≤a i)
    (o : Outside u N q a) :
    Free (Base l) (variableAt u q) (variableAt u a) := by
  change AlgebraicIndependent (Base l) (pair u q a)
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
  convert (columns l x y o n).comp f inj using 1
  funext m
  rw [Function.comp_apply,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  rfl

#print axioms cols
#print axioms columns
#print axioms free
end
end SigmaLong
