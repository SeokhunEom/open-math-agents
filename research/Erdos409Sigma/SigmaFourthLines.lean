import SigmaFourthCharts

/-! Affine congruences and differentiation at fixed fourth-power base. -/

namespace SigmaFourth
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaDouble
variable {A I F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]
variable {s : A → F} {d : Columns A I → Derivation ℚ F F} {a q : I → F}
variable {T : Set E} {P Q : Derivation ℚ E E} {X Y Z R : E}
variable {i j : I} {k : Fin 2} {φ : E →+* F}
variable {M B C : F} {w b r : I → F}

structure Lines (s : A → F) (M B C : F) (a q w b r : I → F) : Prop where
  modulus : M∈Hull s
  offset : B∈Hull s
  slope : C∈Hull s
  ne : M≠0
  hash : ∀ i,M*w i=B+(a i+C*q i)
  square : ∀ i,b i*(r i)^2+1=(a i+1)*((q i)^4+(q i)^3+(q i)^2+q i+1)

variable (h : Lines s M B C a q w b r)
include h

lemma Lines.member (i) :
    w i ∈ Hull (vars s a q) ∧ b i*(r i)^2 ∈ Hull (vars s a q) := by
  have ea := initial_a s a q i
  have eq := initial_q s a q i
  constructor
  · rw [show w i = (B+(a i+C*q i))/M from (eq_div_iff h.ne).mpr
      ((mul_comm _ _).trans (h.hash i))]
    exact div_mem (add_mem (inside s a q h.offset)
      (add_mem ea (mul_mem (inside s a q h.slope) eq))) (inside s a q h.modulus)
  rw [eq_sub_of_add_eq (h.square i)]
  exact sub_mem (mul_mem (add_mem ea (one_mem _))
    (add_mem (add_mem (add_mem (add_mem (pow_mem eq 4) (pow_mem eq 3)) (pow_mem eq 2)) eq) (one_mem _))) (one_mem _)

variable (c : Coordinates (vars s a q) d)
include c
lemma Lines.affine (i j : I) (k) : along d i k (w j) =
    (along d i k (a j) + C*along d i k (q j))/M := by
  have e := congrArg (along d i k) (h.hash j)
  rw [Derivation.leibniz,map_add,map_add,Derivation.leibniz,along_fixed c _ _ h.modulus,
    along_fixed c _ _ h.offset,along_fixed c _ _ h.slope] at e
  simp only [smul_eq_mul,mul_zero,zero_add,add_zero] at e
  exact (eq_div_iff h.ne).mpr ((mul_comm _ _).trans e)

omit c in
lemma Lines.after (i j : I) (k) (p : along d i k (q j)=0) :
    along d i k (b j*(r j)^2) = ((q j)^4+(q j)^3+(q j)^2+q j+1)*along d i k (a j) := by
  have e := congrArg (along d i k) (h.square j)
  rw [map_add,Derivation.map_one_eq_zero,add_zero,Derivation.leibniz _ (a j+1)] at e
  simpa only [map_add,Derivation.map_one_eq_zero,Derivation.leibniz_pow,p,smul_zero,smul_eq_mul,
    mul_zero,add_zero,zero_add] using e

#print axioms Lines.member
#print axioms Lines.affine
#print axioms Lines.after
end
end SigmaFourth
