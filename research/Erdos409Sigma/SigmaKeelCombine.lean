import SigmaKeelGain

/-! Leading coefficient bounds compose both sequentially and under products. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}

lemma Rate.both (a : Rate L k r) (b : Rate L j s) (v : r*s=1) : r=1 ∧ s=1 := by
  have y : r≤ r*s := le_mul_of_one_le_right (zero_le_one.trans a.lo) b.lo
  rw [v] at y
  have c := y.antisymm a.lo
  rw [c,one_mul] at v
  exact ⟨c,v⟩

lemma Gain.trans (a : Gain L k P Q U) (b : Gain L j Q R V) : Gain L (k+j) P R (U ∧ V) := by
  obtain ⟨r,p,e,i⟩ := a.ratio
  obtain ⟨s,q,f,g⟩ := b.ratio
  refine ⟨a.start,b.finish,b.degree.trans a.degree,r*s,p.add q,?_,
    fun v => ⟨i (p.both q v).1,g (p.both q v).2⟩⟩
  rw [f,e,mul_assoc]

lemma Gain.mul (a : Gain L k P Q U) (b : Gain L j F G V) :
    Gain L (k+j) (P*F) (Q*G) (U ∧ V) := by
  obtain ⟨r,p,e,i⟩ := a.ratio
  obtain ⟨s,q,f,g⟩ := b.ratio
  refine ⟨mul_ne_zero a.start b.start,mul_ne_zero a.finish b.finish,?_,r*s,p.add q,?_,
    fun v => ⟨i (p.both q v).1,g (p.both q v).2⟩⟩
  · rw [natDegree_mul a.finish b.finish,natDegree_mul a.start b.start,a.degree,b.degree]
  rw [leadingCoeff_mul,leadingCoeff_mul,Int.cast_mul,Int.cast_mul,e,f]
  ring

#print axioms Rate.both
#print axioms Gain.trans
#print axioms Gain.mul
end
end SigmaKeel
