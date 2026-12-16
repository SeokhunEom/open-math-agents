import SigmaSmallFieldAll

/-! Elementary specializations of the two polynomials occurring on the prime divisor. -/

namespace SigmaResidueRatio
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaSmallField Polynomial

variable {L : Type} [Field L] [CharZero L] {q r t i j : L}

def cycl {R : Type} [CommRing R] (x : R) := x^2+x+1
def lin {R : Type} [CommRing R] (x : R) := 2*x+1
def mass {R : Type} [CommRing R] (x : R) := (1-cycl x)*x^2+cycl x
def sumOf {R : Type} [CommRing R] (a b x : R) := a*lin x+b*cycl x^2

lemma nonzero (h : Transcendental ℚ r) : cycl r≠0 ∧ mass r≠0 ∧ lin r≠0 := by
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have g := specialize h (cycl (X:Polynomial ℚ)) (by simpa [cycl] using e) 0
    norm_num [cycl] at g
  · have g := specialize h (mass (X:Polynomial ℚ)) (by simpa [mass,cycl] using e) 0
    norm_num [mass,cycl] at g
  have g := specialize h (lin (X:Polynomial ℚ)) (by simpa [lin,map_ofNat] using e) 0
  norm_num [lin] at g

omit [CharZero L] in
lemma eval_sum {k : Type} [Field k] [CharZero k] [Algebra k L] (h : Transcendental k r)
    {a b : k} (e : sumOf (algebraMap k L a) (algebraMap k L b) r=0) : a=0 ∧ b=0 := by
  let P := sumOf (C a) (C b) (X:Polynomial k)
  have t : aeval r P=0 := by simpa [P,sumOf,cycl,lin,map_ofNat] using e
  have i := specialize h P t 0
  have j := specialize h P t 1
  norm_num [P,sumOf,cycl,lin] at i j
  constructor
  · linear_combination 3/2*i-1/6*j
  linear_combination -1/2*i+1/6*j

#print axioms nonzero
#print axioms eval_sum
end
end SigmaResidueRatio

/-! A relation between the two old slopes forces a new transcendental coefficient in the residue field. -/

namespace SigmaResidueRatio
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaSmallField Polynomial

variable {L : Type} [Field L] [CharZero L] {q r t i j : L}

structure Ratio (q r t : L) : Prop where
  tr : Transcendental ℚ t
  free : Transcendental (line t) r
  eq : t*cycl r*cycl q^2=mass r*lin q

lemma no_sum {A : IntermediateField ℚ L} (h : Transcendental A r)
    (a : i∈A) (b : j∈A) (e : sumOf i j r=0) : i=0 ∧ j=0 := by
  obtain ⟨k,w⟩ := eval_sum h (a:=⟨i,a⟩) (b:=⟨j,b⟩) e
  exact ⟨congrArg Subtype.val k,congrArg Subtype.val w⟩

lemma ratio (h : AlgebraicIndependent ℚ ![q,r]) (e : t*cycl r*cycl q^2=mass r*lin q) :
    Ratio q r t := by
  have m : Transcendental ℚ r := h.transcendental 1
  have g : t∉line r := by
    intro n
    have p : cycl r∈line r := add_mem (add_mem (pow_mem (SigmaSmallField.self r) 2)
      (SigmaSmallField.self r)) (one_mem _)
    have k : mass r∈line r := add_mem (mul_mem (sub_mem (one_mem _) p)
      (pow_mem (SigmaSmallField.self r) _)) p
    have z := no_sum (trans (SigmaSmallField.separate h)) k (neg_mem (mul_mem n p)) (by
      unfold sumOf
      linear_combination -e)
    exact (nonzero m).2.1 z.1
  exact ⟨(exchange m g).1,(exchange m g).2,e⟩

lemma derive (h : AlgebraicIndependent ℚ ![q,r]) (w : i≠0 ∨ j≠0)
    (e : i*mass r*lin q+j*cycl r*cycl q^2=0) :
    Ratio q r (-j/i) := by
  have g : i≠0 := by
    intro k
    rw [k,zero_mul,zero_mul,zero_add] at e
    have tq : Transcendental ℚ q := h.transcendental 0
    have tr : Transcendental ℚ r := h.transcendental 1
    exact mul_ne_zero (mul_ne_zero (w.resolve_left (not_not.mpr k)) (nonzero tr).1)
      (pow_ne_zero _ (nonzero tq).1) e
  apply ratio h
  field_simp
  linear_combination -e

#print axioms no_sum
#print axioms ratio
#print axioms derive
end
end SigmaResidueRatio

/-! Specialize the equation after clearing the denominator of a proposed rational expression for the first residue. -/

namespace SigmaResidueRatio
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaSmallField Polynomial

variable {L : Type} [Field L] [CharZero L] {q r t i j : L}

lemma specialize_ratio (h : Ratio q r t) (n d : Polynomial (line t))
    (p : q*aeval r d=aeval r n) :
    eval 0 n=0 ↔ eval 0 d=0 := by
  let u : line t := ⟨t,SigmaSmallField.self t⟩
  let P := C u*cycl X*(n^2+n*d+d^2)^2-mass X*(2*n+d)*d^3
  have e : aeval r P=0 := by
    simp only [P,mass,cycl,map_sub,map_mul,map_ofNat,map_one,map_pow,map_add,aeval_C,aeval_X]
    rw [←p]
    have k := h.eq
    unfold mass lin cycl at k
    have eq : algebraMap (line t) L u=t := rfl
    rw [eq]
    linear_combination (aeval r d)^4*k
  have i := specialize h.free P e 0
  norm_num [P,cycl,mass] at i
  have tr0 : u≠0 := fun g => h.tr (by
    have j : t=0 := congrArg Subtype.val g
    rw [j]
    exact isAlgebraic_zero)
  have tr1 : u≠1 := fun g => h.tr (by
    have j : t=1 := congrArg Subtype.val g
    rw [j]
    exact isAlgebraic_one)
  constructor
  · intro v
    rw [v] at i
    have o : (u-1)*eval 0 d^4=0 := by linear_combination i
    by_contra w
    exact mul_ne_zero (sub_ne_zero.mpr tr1) (pow_ne_zero 4 w) o
  intro v
  rw [v] at i
  have o : u*eval 0 n^4=0 := by linear_combination i
  by_contra w
  exact mul_ne_zero tr0 (pow_ne_zero 4 w) o

#print axioms specialize_ratio
end
end SigmaResidueRatio

/-! A ratio of two linear combinations of the slopes cannot give the first residue divided by the second. -/

namespace SigmaResidueRatio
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaSmallField Polynomial

variable {L : Type} [Field L] [CharZero L] {q r t i j : L}

def extra {R : Type} [CommRing R] (x : R) := x^2+2*x+3

theorem exclude (h : Ratio q r t) (a b c d : line t)
    (w : sumOf (c:L) (d:L) r≠0)
    (e : q*sumOf (c:L) (d:L) r=r*sumOf (a:L) (b:L) r) : False := by
  have nr : r≠0 := by
    intro y
    exact h.free (by rw [y];exact isAlgebraic_zero)
  have s := (specialize_ratio h (X*sumOf (C a) (C b) X) (sumOf (C c) (C d) X)
    (by simpa [sumOf,cycl,lin,map_ofNat] using e)).mp (by simp)
  norm_num [sumOf,lin,cycl] at s
  have cd : c= -d := eq_neg_of_add_eq_zero_left s
  subst c
  have k : sumOf ((-d:line t):L) (d:L) r=r*((d:L)*r*extra r) := by
    simp only [sumOf,lin,cycl,extra,IntermediateField.coe_neg]
    ring
  rw [k] at e
  have f : q*((d:L)*r*extra r)=sumOf (a:L) (b:L) r := by
    apply mul_left_cancel₀ nr
    rw [←e]
    ring
  have j := (specialize_ratio h (sumOf (C a) (C b) X) (C d*X*extra X)
    (by simpa [extra,sumOf,cycl,lin,map_ofNat] using f)).mpr (by simp)
  norm_num [sumOf,lin,cycl] at j
  have ab : a= -b := eq_neg_of_add_eq_zero_left j
  subst a
  have u : q*((d:L)*extra r)=r*(b:L)*extra r := by
    apply mul_left_cancel₀ nr
    simp only [sumOf,lin,cycl,extra,IntermediateField.coe_neg] at f ⊢
    linear_combination f
  have v := (specialize_ratio h (X*C b*extra X) (C d*extra X)
    (by simpa [extra,map_ofNat,mul_comm r (b:L)] using u)).mp (by simp)
  norm_num [extra] at v
  apply w
  simp [v,sumOf]

#print axioms exclude
end
end SigmaResidueRatio
