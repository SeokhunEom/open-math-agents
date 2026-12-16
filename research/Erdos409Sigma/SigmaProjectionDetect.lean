import SigmaProjectionSpecialize

/-! The interpolation matrix forces each coefficient on every layer to be zero. -/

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

omit [CharZero E] in
lemma layer_eval (x : Bool → L) (f : I → L) (k : I) (n : Slopes k → ℕ) (t : I × Tile m) :
    MvPolynomial.eval (castPoint L n) (layer k x f t)=
    f t.1 * mon (fun b => x b+∑ j : {j : I // j≠k},f j.val*(n (b,j):L)) t.2 := by
  simp only [layer,map_mul,eval_C,map_pow,natural,mon]

theorem detect (a : Generic x φ) (c : Closed K L)
    (u : LinearIndependent K (tuple f x)) (m₀ : ∀ j,f j∈Surface K x)
    (o : f k=1) (b : I × Tile m → MvPolynomial (Slopes k) K)
    (h : ∑ j,(b j).map (algebraMap K L)*layer k x f j=0) :
    b=0 := by
  obtain ⟨s,e,r⟩ := incidence a c u m₀ ⟨_,o⟩
  have v := invert a c (f:=f) (u.comp Sum.inl Sum.inl_injective) m₀
  let g := fun j => ∑ t,MvPolynomial.aeval (slopes s k) (b (j,t))*mon (offset s k) t
  have z : (values φ f).mulVec g=0 := funext (specialize e o b h)
  have p : g=0 := Matrix.mulVec_injective_of_isUnit v (z.trans (Matrix.mulVec_zero _).symm)
  funext j
  exact intercept r k (fun t => b (j.1,t)) (congrFun p j.1) j.2

#print axioms layer_eval
#print axioms detect
end
end SigmaProjection
