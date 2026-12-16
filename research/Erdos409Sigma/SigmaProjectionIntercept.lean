import SigmaProjectionPlanes

/-! Reading a polynomial identity in the two free intercepts. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}
variable [Fintype I] [DecidableEq I] {f : I → L}

variable {D : I → Bool → Derivation K E E} {s t : Bool × I → E}
variable {W : I → I ⊕ Bool → E}
open MvPolynomial SigmaPencilGrid
open SigmaSurfaceDegree (Tile Index fst snd)
variable {m : ℕ} {k : I}

def mon (w : Bool → E) (t : Tile m) := w true^fst t * w false^snd t

omit [CharZero E] [Fintype I] [DecidableEq I] in
lemma mon_independent {w : Bool → E} (a : AlgebraicIndependent G w) :
    LinearIndependent G (mon (m:=m) w) := by
  have h := (IntermediateField.ai_iff_li_monomials.mp a).comp
    (SigmaTilt.exps (m:=m)) SigmaTilt.distinct
  convert! h using 1
  funext j
  rw [Function.comp_apply,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_bool]
  rfl

omit [CharZero E] [Fintype I] [DecidableEq I] in
lemma coefficient (p : MvPolynomial (Slopes k) K) (s : Bool × I → E) :
    MvPolynomial.aeval (slopes s k) p ∈ adjoin K (Set.range (slopes s k)) := by
  induction p using MvPolynomial.induction_on with
  | C t => rw [aeval_C];exact IntermediateField.algebraMap_mem _ _
  | add _ _ a b => rw [map_add];exact add_mem a b
  | mul_X p i h =>
    rw [map_mul,aeval_X]
    exact mul_mem h (subset_adjoin _ _ (Set.mem_range_self i))

omit [Fintype I] [DecidableEq I] in
lemma intercept (a : AlgebraicIndependent K s) (k : I) (p : Tile m → MvPolynomial (Slopes k) K)
    (e : ∑ j, MvPolynomial.aeval (slopes s k) (p j)*mon (offset s k) j=0) :
    ∀ j,p j=0 := by
  obtain ⟨w,f⟩ := parallel k a
  let b : Tile m → adjoin K (Set.range (slopes s k)) :=
    fun j => ⟨_,coefficient (p j) s⟩
  have t : ∑ j,b j • mon (offset s k) j=0 := e
  intro j
  apply w
  rw [map_zero]
  have u := congrArg Subtype.val (Fintype.linearIndependent_iff.mp (mon_independent f) b t j)
  exact u

#print axioms mon_independent
#print axioms coefficient
#print axioms intercept
end
end SigmaProjection
