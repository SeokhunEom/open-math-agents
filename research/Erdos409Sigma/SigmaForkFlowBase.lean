import SigmaForkFlowVanish

/-! Pull a vanishing iterate down from the extended field. -/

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

lemma part_iff : a∈part D 0 ↔ ∃ n : ℕ,D^[n] a=0 := by
  rw [part,mem_maxGenEigenspace]
  simp only [zero_smul,sub_zero,Module.End.pow_apply]
  rfl

lemma recover_zero
    (j : ∀ x y : K, M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y))
    (v : algebraMap K E a∈part (M.act (algebraMap K E q)) 0) :
    a∈part (L.act q) 0 := by
  obtain ⟨n,t⟩ := part_iff.mp v
  apply part_iff.mpr
  have e : Function.Semiconj (algebraMap K E) (L.act q) (M.act (algebraMap K E q)) :=
    fun y => (j q y).symm
  exact ⟨n,(map_eq_zero_iff _ (algebraMap K E).injective).mp ((e.iterate_right n a).trans t)⟩

lemma recover_ne
    (j : ∀ x y : K, M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y))
    (v : b*L.act q (L.act q b)≠(L.act q b)^2) :
    algebraMap K E b*M.act (algebraMap K E q) (M.act (algebraMap K E q) (algebraMap K E b))
      ≠(M.act (algebraMap K E q) (algebraMap K E b))^2 := by
  rw [j,j,←map_mul,←map_pow]
  exact (algebraMap K E).injective.ne v

#print axioms part_iff
#print axioms recover_zero
#print axioms recover_ne
end
end SigmaForkFlow
