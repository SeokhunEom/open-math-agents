import SigmaSpinExclude

/-! Specialize a finitely generated algebra into a closed field, keeping the kernel of a given point. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {F K R C : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Field C]
variable {S : Subalgebra F K} {D : K →+ K} {φ : K →+* R} {ι : K →+* C}
variable {a q r t x y : K} {s : ℚ} {n i j L : ℕ}

theorem specialize (F : Type) [Field F] [Algebra F K] [Algebra.FiniteType F K]
    [IsAlgClosed C] (φ : K →+* R) (ι : K →+* C) :
    ∃ ψ : K →+* C, (∀ x, φ x=0 → ψ x=0) ∧
      ∀ c, ψ (algebraMap F K c)=ι (algebraMap F K c) := by
  let f := ι.comp (algebraMap F K)
  let ac := f.toAlgebra
  obtain ⟨I,hI,p⟩ := Ideal.exists_le_maximal (RingHom.ker φ) (RingHom.ker_ne_top φ)
  let qI := Ideal.Quotient.field I
  have : Module.Finite F (K ⧸ I) := finite_of_finite_type_of_isJacobsonRing F (K ⧸ I)
  let j : (K ⧸ I) →ₐ[F] C := IsAlgClosed.lift
  let g := j.comp (Ideal.Quotient.mkₐ F I)
  refine ⟨g.toRingHom,?_,g.commutes⟩
  intro x hx
  have e : Ideal.Quotient.mkₐ F I x=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (p (RingHom.mem_ker.mpr hx))
  exact (congrArg j e).trans (map_zero j)

#print axioms specialize
end
end SigmaSpin
