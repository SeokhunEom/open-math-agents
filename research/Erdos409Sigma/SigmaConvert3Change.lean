import SigmaCoding3Roots

/-! Rewrite equations on the state and three bases in the four prime coordinates. -/

namespace SigmaConvert3
noncomputable section
open MvPolynomial
open scoped Classical
open SigmaCoding3 (Quad)
variable {K L : Type} [Field K] [Field L] [Algebra K L]

abbrev Idx := Option (Fin 3)
abbrev State (K : Type) [Field K] := MvPolynomial Idx K

def sub (K : Type) [Field K] : Idx → Quad K
  | none => X 0*X 1^2
  | some i => ![X 1,X 2,X 3] i

def transform (K : Type) [Field K] : State K →ₐ[K] Quad K := aeval (sub K)

lemma inject (K : Type) [Field K] : Function.Injective (transform K) := by
  let M := FractionRing (State K)
  let f := IsScalarTower.toAlgHom K (State K) M
  let y := f (X (some 0))
  have m : y ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective (State K) M)).mpr (X_ne_zero _)
  let g : Quad K →ₐ[K] M := aeval ![f (X none)/y^2,y,f (X (some 1)),f (X (some 2))]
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

def arguments (a q r z : L) : Idx → L
  | none => a*q^2
  | some i => ![q,r,z] i

lemma convert_eval (a q r z : L) (p : State K) :
    aeval ![a,q,r,z] (transform K p) = aeval (arguments a q r z) p := by
  rw [transform,comp_aeval_apply]
  congr 2
  funext j
  cases j with
  | none => simp [sub,arguments]
  | some i => fin_cases i <;> simp [sub,arguments]

#print axioms inject
#print axioms convert_eval
end
end SigmaConvert3
