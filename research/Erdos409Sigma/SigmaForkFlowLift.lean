import SigmaForkFlowModel
import SigmaForkFlowBase

/-! Extend the two square identities and all three differential inequalities to a larger field. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F}
open SigmaJacobianPlane
variable {E H : Type} [Field E] [Field H] [Algebra K E] [Algebra H E]
variable {M : SigmaWeight.Bracket H E}

variable [Algebra F E] [Algebra F H] [IsScalarTower F K E] [IsScalarTower F H E]

lemma Model.lift (h : Model L V W q r y b x a c A B s) (M : SigmaWeight.Bracket H E)
    (j : ∀ x y : K,M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y)) :
    let I := algebraMap K E
    Model M (Submodule.span H (I '' (V : Set K))) (Submodule.span H (I '' (W : Set K)))
      (I q) (I r) (I y) (I b) (I x) (I a) (I c) (I A) (I B) (algebraMap F H s) := by
  let I := algebraMap K E
  have v {z : K} (hz : z∈V) : I z∈Submodule.span H (I '' (V : Set K)) :=
    Submodule.subset_span ⟨z,hz,rfl⟩
  have w {z : K} (hz : z∈W) : I z∈Submodule.span H (I '' (W : Set K)) :=
    Submodule.subset_span ⟨z,hz,rfl⟩
  have z (u : K) (t : u≠0) : I u≠0 := (map_ne_zero_iff I I.injective).mpr t
  refine ⟨transfer M j h.act,v h.qv,v h.rv,v h.yv,w h.bw,w h.xw,w h.aw,w h.cw,?_,?_,
    (map_ne_zero_iff _ (algebraMap F H).injective).mpr h.scale,z _ h.nA,z _ h.nB,
    ?_,?_,?_,?_,recover_ne j h.before,recover_ne j h.move,recover_ne j h.vary,?_⟩
  · simpa only [map_add,map_mul,map_one,map_pow] using congrArg (algebraMap K E) h.step
  · have e : algebraMap K E (s • q) = (algebraMap F H s) • (algebraMap K E q) := by
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,
        ←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
    simpa only [map_add,map_mul,map_one,map_pow,e] using congrArg (algebraMap K E) h.alt
  · rw [j,h.dA,map_zero]
  · rw [j,h.dB,map_zero]
  · rw [←map_pow,←map_mul,j,h.left,map_mul,map_mul]
  · rw [←map_pow,←map_mul,j,h.right,map_mul,map_mul]
  · rw [j]
    exact z _ h.next

#print axioms Model.lift
end
end SigmaForkFlow
