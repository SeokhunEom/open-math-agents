import SigmaOrbitSpans

/-! Descend the inverse back from an algebraic extension of the constants. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
open SigmaJacobianPlane
open SigmaWeight (stable)
variable {L : SigmaWeight.Bracket F K} {S T : Set K} {u : K}
variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

theorem transport [Algebra.IsAlgebraic F H] [IsAlgClosed H] [CharZero H]
    [FiniteDimensional F V] [FiniteDimensional F W] (M : SigmaWeight.Bracket H E)
    (j : ∀ x y : K, M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y))
    (d : Action L V W) (one : (1:K)∈V) (m : a∈V) (k : b∈V) (v : u∈W)
    (e : b*r^2+1=(a+1)*(u^2+u+1)) (a₁ : a+1≠0) (r₁ : r≠0)
    (l : L.act a u=r) :
    (a+1)⁻¹∈Algebra.adjoin F (W : Set K) ∨ r⁻¹∈Algebra.adjoin F (W : Set K) := by
  let I := algebraMap K E
  let P := Submodule.span H (I '' (V : Set K))
  let Q := Submodule.span H (I '' (W : Set K))
  have : FiniteDimensional H P := finite_span
  have : FiniteDimensional H Q := finite_span
  have into (x : K) (h : x∈V) : I x∈P := Submodule.subset_span ⟨x,h,rfl⟩
  have h : I u∈Q := Submodule.subset_span ⟨u,v,rfl⟩
  have i : I b*I r^2+1=(I a+1)*(I u^2+I u+1) := by
    simpa only [map_mul,map_add,map_pow,map_one] using congrArg I e
  have z : M.act (I a) (I u)=I r := (j a u).trans (congrArg I l)
  have t : 1∈P := by simpa using into _ one
  have c : I a+1≠0 := by simpa using (map_ne_zero_iff I I.injective).mpr a₁
  rcases row (transfer M j d) t (into _ m) (into _ k) h i c
      ((map_ne_zero_iff I I.injective).mpr r₁) z with g|g
  · apply Or.inl
    apply SigmaJacobianPlane.descend (E:=E) (H:=H) (show a+1∈(W : Set K) from d.inc (V.add_mem m one)) a₁
    rw [map_add,map_one]
    exact g
  apply Or.inr
  have w : r∈W := l ▸ d.high a m u v
  exact SigmaJacobianPlane.descend (show r∈(W : Set K) from w) r₁ g

#print axioms transport
end
end SigmaOrbit
