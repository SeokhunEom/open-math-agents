import SigmaCellFree

/-! Extract a bounded rectangle of rational coefficients on the label. -/

namespace SigmaCell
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
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}

lemma from_columns (p : ∀ n : ℕ,LinearIndependent (lookup l c) (column (n:=n) u x y)) :
    AlgebraicIndependent (localField l c) (pair u x y) := by
  change AlgebraicIndependent (lookup l c) (pair u x y)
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
  convert (p n).comp f inj using 1
  funext m
  rw [Function.comp_apply,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  rfl

lemma polynomial (p : ¬AlgebraicIndependent (localField l c) (pair u x y)) :
    ∃ n : ℕ,∃ w : ℕ → Fin n × Fin n → ℚ,Small u N c w ∧
      ∀ᶠ i in u,w i≠0 ∧ atPoint (w i) (x i,y i)=0 := by
  have h := mt from_columns p
  push Not at h
  obtain ⟨n,b⟩ := h
  rw [Fintype.linearIndependent_iff] at b
  push Not at b
  obtain ⟨v,e,t,h⟩ := b
  have ne : (v t : U u)≠0 := fun eq => h (Subtype.ext eq)
  let w := fun i j => (v j : U u).rep i
  have sm : Small u N c w := SigmaLookup.tuple (fun j => mem_lookup.mp (v j).property)
  have nw : ∀ᶠ i in u,w i≠0 := by
    have hv : liftQ u (v t : U u).rep≠0 := by rwa [liftQ,mk_rep]
    filter_upwards [mk_ne_zero.mp hv] with i hi
    exact fun he => hi (congrFun he t)
  exact ⟨n,w,sm,nw.and (mk_eq_zero.mp ((evaluate v x y).symm.trans e))⟩

#print axioms from_columns
#print axioms polynomial
end
end SigmaCell
