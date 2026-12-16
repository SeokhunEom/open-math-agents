import SigmaHashScore

/-! Distinct arrays of coefficients determine distinct rational polynomials in the prescribed degree box. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

variable {L : ℕ}

def poly (f : Cube H D → Fin L) : MvPolynomial H ℚ :=
  ∑ t,monomial (powers H D t).val ((f t).val:ℚ)

lemma coord (f : Cube H D → Fin L) (s : Cube H D) :
    (poly f).coeff (powers H D s).val = (f s).val := by
  rw [poly,coeff_sum,sum_eq_single s]
  · simp only [coeff_monomial,↓reduceIte]
  · intro t _ h
    have m : (powers H D t).val ≠ (powers H D s).val :=
      fun e => h ((powers H D).injective (Subtype.ext e))
    simp only [coeff_monomial,m,↓reduceIte]
  simp

lemma box (f : Cube H D → Fin L) : poly f ∈ restrictDegree H ℚ D := by
  apply Submodule.sum_mem
  intro t _
  exact (monomial_mem_restrictSupport ℚ).mpr (Or.inl (powers H D t).property)

lemma value (f : Cube H D → Fin L) (x : H → ℕ) :
    aeval (point x) (poly f) = (score x f : ℚ) := by
  simp [poly,aeval_monomial,score,entry,Finsupp.prod,point]

lemma interpolate {f g : Cube H D → Fin L} (t : f ≠ g) :
    ∃ p : MvPolynomial H ℚ, p ∈ restrictDegree H ℚ D ∧ p ≠ 0 ∧
      ∀ x, score x f = score x g → aeval (point x) p = 0 := by
  refine ⟨poly f-poly g,Submodule.sub_mem _ (box _) (box _),sub_ne_zero.mpr ?_,?_⟩
  · intro u
    apply t
    funext s
    apply Fin.ext
    have e := congrArg (fun p : MvPolynomial H ℚ => p.coeff (powers H D s).val) u
    simp only [coord] at e
    exact_mod_cast e
  intro x e
  rw [map_sub,value,value,e,sub_self]

#print axioms coord
#print axioms box
#print axioms value
#print axioms interpolate
end
end SigmaSieveHash
