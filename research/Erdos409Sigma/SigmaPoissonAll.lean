import SigmaMovingSpaceAll

/-! Normalize the rank two determinant to a biderivation on the common field. -/

namespace SigmaPoisson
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
open SigmaFirstFrame
open SigmaMovingSpace (ground)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {t : U u}

def ham (D E : Derivation ℚ (U u) (U u)) (r x : U u) :=
  (D x/r) • E-(E x/r) • D

lemma eval : ham D E r x y=(D x*E y-E x*D y)/r := by
  change D x/r*E y-E x/r*D y=_
  ring

lemma skew : ham D E r x y= -ham D E r y x := by
  rw [eval,eval]
  ring

lemma at_q (s : Space l K q a r b z c) (h : Frame l K q a r D E) :
    ham D E r q x=E x := by
  rw [eval,h.dq,h.eq,zero_mul,sub_zero,mul_div_cancel_left₀ _ s.hr.nz]

lemma at_a (s : Space l K q a r b z c) (h : Frame l K q a r D E) :
    ham D E r a x= -D x := by
  rw [eval,h.da,h.ea,div_eq_iff s.hr.nz]
  ring

lemma at_r (s : Space l K q a r b z c) (h : Frame l K q a r D E) (p : ¬Full l K)
    (m : x∈K) : ham D E r r x= ⁅D,E⁆ x := by
  have k := flat s h p (safe_lie h.left h.right) m
  rw [comm_q h,comm_a h] at k
  rw [eval,div_eq_iff s.hr.nz]
  linear_combination -k

lemma member (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (m : x∈K) (n : y∈K) : ham D E r x y∈K := by
  rw [eval]
  exact div_mem (sub_mem (mul_mem (h.left.stable _ m) (h.right.stable _ n))
    (mul_mem (h.right.stable _ m) (h.left.stable _ n))) s.rl.mem

#print axioms eval
#print axioms skew
#print axioms at_q
#print axioms at_a
#print axioms at_r
#print axioms member
end
end SigmaPoisson

/-! An identity for the second minor and a Bezout identity remove the scale denominator. -/

namespace SigmaPoisson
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
open SigmaFirstFrame
open SigmaMovingSpace (ground)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {t : U u}

lemma minor (s : Space l K q a r b z c) (h : Frame l K q a r D E) (p : ¬Full l K)
    (m : x∈K) (n : y∈K) :
    E r*ham D E r x y=E x*⁅D,E⁆ y-E y*⁅D,E⁆ x := by
  rw [←at_r s h p m,←at_r s h p n,eval,eval,eval]
  ring

lemma clear (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (m : r*x∈regular l) (n : E r*x∈regular l) : x∈regular l := by
  have e : ((a+1)*E b-b*r)*r+(a+1)*(2*b)*E r=1 := by
    have k := (slopes s h).2
    unfold phi at k
    linear_combination -(a+1)*k-s.e
  have g := add_mem s.al.reg (one_mem _)
  have v := (s.bl.act h.right).reg
  have t := mul_mem (show (2:U u)∈regular l by norm_num) s.bl.reg
  have w := add_mem (mul_mem (sub_mem (mul_mem g v) (mul_mem s.bl.reg s.rl.reg)) m)
    (mul_mem (mul_mem g t) n)
  rwa [←mul_assoc _ r x,←mul_assoc _ (E r) x,←add_mul,e,one_mul] at w

lemma scale (s : Space l K q a r b z c) (D E : Derivation ℚ (U u) (U u)) :
    r*ham D E r x y=D x*E y-E x*D y := by
  rw [eval,mul_div_cancel₀ _ s.hr.nz]

lemma point (s : Space l K q a r b z c) (h : Frame l K q a r D E) (p : ¬Full l K)
    (m : Point l K x) (n : Point l K y) : Point l K (ham D E r x y) := by
  have g : Grade l (r*ham D E r x y) 2 := by
    rw [scale s]
    exact smaller (combine (m:=1) (n:=1) (m.act h.left).grade (n.act h.right).grade)
      (combine (m:=1) (n:=1) (m.act h.right).grade (n.act h.left).grade)
  refine ⟨member s h m.mem n.mem,s.hr.lower _ _ g (clear s h g.1 ?_)⟩
  rw [minor s h p m.mem n.mem]
  have j := safe_lie h.left h.right
  exact sub_mem (mul_mem (m.act h.right).reg (n.act j).reg)
    (mul_mem (n.act h.right).reg (m.act j).reg)

#print axioms minor
#print axioms clear
#print axioms scale
#print axioms point
end
end SigmaPoisson

/-! An element of negligible height induces a constant translation on the degree one elements and kills all small coefficients. -/

namespace SigmaPoisson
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
open SigmaFirstFrame
open SigmaMovingSpace (ground)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {t : U u}

lemma lift (m : x∈Ground l K) : Point l K x :=
  ⟨m.1,raise (grade_zero.mpr m.2) (by decide)⟩

lemma translate (s : Space l K q a r b z c) (h : Frame l K q a r D E) (p : ¬Full l K)
    (m : t∈Ground l K) (n : Point l K y) : ham D E r t y∈Ground l K := by
  have a := point s h p (lift m) n
  refine ⟨a.mem,grade_zero.mp (s.hr.lower _ 0 ?_ a.reg)⟩
  rw [scale s]
  exact smaller (SigmaGradeRing.scalar (ground h.left m).2 (n.act h.right).grade)
    (SigmaGradeRing.scalar (ground h.right m).2 (n.act h.left).grade)

lemma annihilate (s : Space l K q a r b z c) (h : Frame l K q a r D E) (p : ¬Full l K)
    (m : t∈Ground l K) (n : y∈Ground l K) : ham D E r t y=0 := by
  have a := translate s h p m (lift n)
  have b : r*ham D E r t y∈Ground l K := by
    rw [scale s]
    exact sub_mem (mul_mem (ground h.left m) (ground h.right n))
      (mul_mem (ground h.right m) (ground h.left n))
  by_contra j
  have g := (Ground l K).div_mem b a
  rw [mul_div_cancel_right₀ _ j] at g
  exact s.hr.nonunit (ground_reg ((Ground l K).inv_mem g))

#print axioms lift
#print axioms translate
#print axioms annihilate
end
end SigmaPoisson
