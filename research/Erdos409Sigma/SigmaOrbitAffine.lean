import SigmaOrbitAxis

/-! In the remaining nilpotent case the large coordinate is affine and the cofactor is quadratic along the Hamiltonian flow. -/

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
variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

theorem affine (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4)) (n : ∀ s : F,b≠s • a)
    (a₁ : a≠0) (r₁ : L.act a x ≠ 0) :
    L.act a (L.act a x)=0 ∧ L.act a (L.act a b)=2*a := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have z := nilpotent d m k u e n a₁
  have x₀ : x≠0 := fun s => r₁ (by rw [s,Derivation.map_zero])
  obtain ⟨t,w,i⟩ := depth z x₀
  cases t with
  | zero => exact (r₁ (by rw [i.start,i.base,zero_smul])).elim
  | succ j =>
    have g : L.act a (3*a-4)=0 := by
      rw [map_sub,Derivation.leibniz,L.self,numeral _ 3,numeral _ 4]
      simp
    have h := second_order e (L.self _) g a₁ (contains (d.low _ m) k)
      (by simpa using n 0) i
    have c := curvature e (L.self _) g r₁ h i
    by_cases s : j=0
    · subst j
      exact ⟨by rw [i.zero_step.start,i.base,zero_smul],by simpa using c⟩
    obtain ⟨p,r,f⟩ := weight c (Nat.succ_pos _)
    have l := axis_flow f (D:=L.act a) (b:=b) rfl (L.skew _ _)
    have y := d.low _ m _ k
    have a₀ : L.act a (L.act a b)≠0 :=
      fun t => mul_ne_zero two_ne_zero a₁ (c.symm.trans (by rw [t,mul_zero]))
    obtain ⟨v,b₀,v₀⟩ := choose_vertex h a₀ l (contains (d.low _ y) y)
    obtain ⟨tx,tw⟩ := terminal_order i
    have t₀ : (L.act a)^[j+1+1] x=0 := by
      rw [Function.iterate_succ_apply',tx,tw]
    exact (at_vertex e (L.self _) r₁ a₁ h t₀ c (by omega) f l r
      (contains (d.high _ y) u) (contains (d.low _ y) k) (axis f) v₀ b₀).elim

#print axioms affine
end
end SigmaOrbit
