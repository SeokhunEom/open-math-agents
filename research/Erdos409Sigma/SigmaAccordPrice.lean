import SigmaAccordNonzero

/-! The same triangular Jacobian accepts both types of transition. -/

namespace SigmaAccord
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
variable {w x a y b c N M r s t u v k j m n : ℕ}

def Pays (P : FinPlace ℚ) (x a c y : ℕ) (i : Chart w) :=
  ord P (y:ℤ)+fee (point (x:ℚ) a c i) P.place ≤ log (P.abv (factor (x:ℚ) a c i))

lemma Row.price (h : Row w M x a c y b) (P : FinPlace ℚ) :
    ∃ i : Chart w,Pays P x a c y i := by
  rcases h.caseOf with ⟨t,_,rfl,g⟩|g
  · obtain ⟨i,s⟩ := g.price P
    refine ⟨.left i,?_⟩
    have p : (x:ℚ)≠0 := by exact_mod_cast h.xp.ne'
    rw [Pays,point,factor,Nat.cast_mul,mul_div_cancel_right₀ _ p]
    exact s
  obtain ⟨i,s⟩ := g.price P
  exact ⟨.right i,s⟩

section
variable {K : Type} [Field K] [CharZero K] {x a c : K}

lemma diff_point (δ : Derivation ℚ K K) (ok : ∀ j : Chart w,point x a c j≠0)
    (fixed : δ (a*x)=0) (e : δ c=0) (j : Chart w) :
    ld δ (point x a c j)=factor x a c j*ld δ x := by
  cases j with
  | base => rw [point,factor,one_mul]
  | left j =>
    have z : x≠0 := ok .base
    have m : δ (a/x*x^2)=0 := by rw [show a/x*x^2=a*x by field_simp,fixed]
    exact SigmaCargo.diff_point δ (fun i => ok (.left i)) m e j
  | right j => exact SigmaDuet.diff_point δ (fun i => ok (.right i)) fixed e j
end

#print axioms Row.price
#print axioms diff_point
end
end SigmaAccord
