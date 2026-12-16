import SigmaOrbitAffine

/-! An explicit inverse for the square factor in the affine case. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeight (stable)
variable {L : SigmaWeight.Bracket F K}

omit [CharZero F] in
lemma explicit (e : b*r^2=a*x^2+(3*a-4)) (l : r*h=2*a*x)
    (g : D a=-(2*a)) :
    r*(h*D x-D b*r-2*b*D r-2*b*r)=8 := by
  have m := congrArg D e
  rw [sq,sq,map_add,map_sub,D.leibniz,D.leibniz a,D.leibniz x,D.leibniz r r,
    D.leibniz (3:K) a,numeral _ 3,numeral _ 4,g] at m
  simp only [smul_eq_mul] at m
  linear_combination (D x)*l-2*e-m

variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

theorem inverse (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4)) (n : ∀ s : F,b≠s • a)
    (a₁ : a≠0) (r₁ : L.act a x ≠ 0) :
    ∃ h∈W,∃ y∈W,∃ z∈W,∃ v∈W,
      L.act a x*(h*y-z*L.act a x-2*b*v-2*b*L.act a x)=8 := by
  obtain ⟨s,t⟩ := affine d m k u e n a₁ r₁
  have g : L.act a (3*a-4)=0 := by
    rw [map_sub,Derivation.leibniz,L.self,numeral _ 3,numeral _ 4]
    simp
  have h := d.low _ m _ k
  have q := ladder e (L.self _) g r₁
    (by rw [t,Derivation.leibniz,L.self,numeral _ 2]; simp) 0
  rw [Function.iterate_zero_apply,s] at q
  have z : L.act a x * L.act a b=2*a*x := by
    norm_num at q
    linear_combination q
  exact ⟨_,d.inc h,_,d.high _ h _ u,_,d.inc (d.low _ h _ k),
    _,d.high _ h _ (d.high _ m _ u),explicit e z (by rw [L.skew _ a,t])⟩

#print axioms explicit
#print axioms inverse
end
end SigmaOrbit
