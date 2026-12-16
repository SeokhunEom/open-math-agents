import SigmaEncodingTypes

/-! Replacing the original state by its monomial in the two prime coordinates preserves nonvanishing. -/

namespace SigmaConvert
noncomputable section
open MvPolynomial
open scoped Classical
open SigmaCorrespondence (Triple)
variable {K L : Type} [Field K] [Field L] [Algebra K L]

abbrev Idx := Option (Fin 2)
abbrev State (K : Type) [Field K] := MvPolynomial Idx K

def sub (K : Type) [Field K] : Idx → Triple K
  | none => X 0*X 1^2
  | some i => ![X 1,X 2] i

def transform (K : Type) [Field K] : State K →ₐ[K] Triple K := aeval (sub K)

lemma inject (K : Type) [Field K] : Function.Injective (transform K) := by
  let M := FractionRing (State K)
  let f := IsScalarTower.toAlgHom K (State K) M
  let y := f (X (some 0))
  have m : y ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective (State K) M)).mpr (X_ne_zero _)
  let g : Triple K →ₐ[K] M := aeval ![f (X none)/y^2,y,f (X (some 1))]
  have e : g.comp (transform K)=f := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | none =>
      rw [AlgHom.comp_apply,transform,aeval_X,sub,map_mul,map_pow]
      simp only [g,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one]
      exact div_mul_cancel₀ _ (pow_ne_zero _ m)
    | some i =>
      rw [AlgHom.comp_apply,transform,aeval_X,sub]
      fin_cases i <;> simp [g,y]
  intro p q t
  apply IsFractionRing.injective (State K) M
  change f p=f q
  rw [←e,AlgHom.comp_apply,AlgHom.comp_apply,t]

#print axioms inject
end
end SigmaConvert
