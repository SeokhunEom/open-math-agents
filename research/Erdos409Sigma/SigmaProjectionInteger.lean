import SigmaProjectionDetect

/-! Project independent affine coordinates with integers while preserving a prescribed array of monomials. -/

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

theorem projection [CharZero K] [CharZero L] (a : AlgebraicIndependent K x) (c : Closed K L)
    (u : LinearIndependent K (tuple f x)) (g : ∀ j,f j∈Surface K x)
    (o : f k=1) (m : ℕ) :
    ∃ n : Slopes k → ℕ,LinearIndependent K (fun t : I × Tile m =>
      f t.1 * mon (fun b => x b+∑ j : {j : I // j≠k},f j.val*(n (b,j):L)) t.2) := by
  by_contra! h
  have t (n : Slopes k → ℕ) : ¬LinearIndependent K (fun t : I × Tile m =>
      MvPolynomial.eval (castPoint L n) (layer k x f t)) := by
    simp only [layer_eval]
    exact h n
  obtain ⟨b,v,e⟩ := universal _ t
  obtain ⟨R,d,y,φ,h⟩ := copies I a
  have : CharZero R := by
    refine ⟨fun i j n => Nat.cast_injective (R:=K) ?_⟩
    apply (algebraMap K R).injective
    rwa [map_natCast,map_natCast]
  exact v (detect (φ:=φ) h c u g o b e)

#print axioms projection
end
end SigmaProjection
