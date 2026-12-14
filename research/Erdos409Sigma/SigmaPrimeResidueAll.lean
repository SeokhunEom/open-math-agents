import SigmaGradeRingAll

/-! Lifting integer Bezout identities to the ring of sequences with subpower denominator. -/

namespace SigmaPrimeResidue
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
open SigmaGenericPair (variableAt)

variable {u : Ultrafilter ℕ} {N p h : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u}

def Apart (l : Tendsto N u atTop) (x y : U u) :=
  ∃ a b : U u,a∈regular l ∧ b∈regular l ∧ x*a+y*b=1

lemma coprime (l : Tendsto N u atTop) (c : ∀ᶠ i in u,(p i).Coprime (h i)) :
    Apart l (variableAt u p) (variableAt u h) := by
  refine ⟨_,_,int_mem l (fun i => (p i).gcdA (h i)),int_mem l (fun i => (p i).gcdB (h i)),?_⟩
  rw [variableAt,variableAt,←map_mul,←map_mul,←map_add,←map_one (liftQ u)]
  apply mk_eq_mk.mpr
  filter_upwards [c] with i hi
  simp only [Pi.add_apply,Pi.mul_apply,Pi.one_apply]
  have e := Nat.gcd_eq_gcd_ab (p i) (h i)
  rw [hi.gcd_eq_one] at e
  exact_mod_cast e.symm

lemma numerator (l : Tendsto N u atTop) {a : ℕ → ℤ}
    (c : ∀ᶠ i in u,¬(p i:ℤ)∣a i) (d : ∀ᶠ i in u,(p i).Prime) :
    Apart l (variableAt u p) (liftQ u (fun i => (a i:ℚ))) := by
  refine ⟨_,_,int_mem l (fun i => (p i:ℤ).gcdA (a i)),int_mem l (fun i => (p i:ℤ).gcdB (a i)),?_⟩
  rw [variableAt,←map_mul,←map_mul,←map_add,←map_one (liftQ u)]
  apply mk_eq_mk.mpr
  filter_upwards [c,d] with i hi hp
  simp only [Pi.add_apply,Pi.mul_apply,Pi.one_apply]
  rw [Int.natCast_dvd] at hi
  have t := (hp.coprime_iff_not_dvd.mpr hi).gcd_eq_one
  have e := Int.gcd_eq_gcd_ab (p i) (a i)
  rw [Int.gcd_def,Int.natAbs_natCast,t] at e
  exact_mod_cast e.symm

lemma factor (c : Apart l x (y*z)) (p : z∈regular l) : Apart l x y := by
  obtain ⟨a,b,g,t,k⟩ := c
  exact ⟨a,z*b,g,mul_mem p t,by rwa [←mul_assoc]⟩

#print axioms factor

#print axioms coprime
#print axioms numerator
end
end SigmaPrimeResidue

/-! A regular element is either a multiple of a large prime or relatively prime to it in the regular ring. -/

namespace SigmaPrimeResidue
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
open SigmaGenericPair (variableAt)

variable {u : Ultrafilter ℕ} {N p h : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u}

def Div (l : Tendsto N u atTop) (x y : U u) := ∃ a∈regular l,y=x*a

lemma split (g : x∈regular l) (d : ∀ᶠ i in u,(p i).Prime) :
    Div l (variableAt u p) x ∨ Apart l (variableAt u p) x := by
  let a := fun i => (x.rep i).num
  let b := fun i => (x.rep i).den
  let w := liftQ u (fun i => (a i:ℚ))
  have eq : x*variableAt u b=w := by
    unfold w variableAt
    rw [←mk_rep x,←map_mul]
    exact mk_eq_mk.mpr (.of_forall fun i => Rat.mul_den_eq_num _)
  by_cases c : ∀ᶠ i in u,(p i:ℤ)∣a i
  · left
    let t := fun i => a i/(p i:ℤ)
    have j : w=variableAt u p*liftQ u (fun i => (t i:ℚ)) := by
      rw [variableAt,←map_mul]
      apply mk_eq_mk.mpr
      filter_upwards [c] with i hi
      simp only [Pi.mul_apply]
      exact_mod_cast (Int.mul_ediv_cancel' hi).symm
    have h : (variableAt u b)⁻¹∈regular l := by
      rw [mem_regular,variableAt,liftQ,←mk_inv]
      apply cheap_mk.mpr
      apply (mem_regular.mp g).mono
      refine .of_forall fun i => ?_
      simp only [Pi.inv_apply,SigmaDenominators.cost,Rat.inv_natCast_den_of_pos
        (show 0< b i from (x.rep i).den_pos)]
      exact le_rfl
    have k : variableAt u b≠0 := mk_ne_zero.mpr (.of_forall fun i =>
      by exact_mod_cast (x.rep i).den_nz)
    refine ⟨_,mul_mem (int_mem l t) h,?_⟩
    rw [←mul_assoc,←j,←eq,mul_inv_cancel_right₀ k]
  right
  have e := numerator l (Ultrafilter.eventually_not.mpr c) d
  change Apart l (variableAt u p) w at e
  rw [←eq] at e
  exact factor e (nat_mem l b)

#print axioms split
end
end SigmaPrimeResidue

/-! A large prime generates a maximal ideal in the ring of regular elements. -/

namespace SigmaPrimeResidue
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
open SigmaGenericPair (variableAt)

variable {u : Ultrafilter ℕ} {N p h : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u}

structure LargePrime (l : Tendsto N u atTop) (z : U u) : Prop where
  nz : z≠0
  reg : z∈regular l
  nonunit : z⁻¹∉regular l
  cases : ∀ x∈regular l, Div l z x ∨ Apart l z x
  lower : ∀ x m,Grade l (z*x) (m+1) → x∈regular l → Grade l x m

lemma prime (l : Tendsto N u atTop) (g : ∀ᶠ i in u,N i≤ p i)
    (d : ∀ᶠ i in u,(p i).Prime) : LargePrime l (variableAt u p) :=
  ⟨(large l g).1,nat_mem l p,(large l g).2,fun _ h => split h d,
    fun _ _ h t => SigmaGradeRing.lower h t g⟩

def modulus (h : LargePrime l z) : Ideal (regular l) :=
  Ideal.span {⟨z,h.reg⟩}

lemma divides (h : LargePrime l z) (a : regular l) : a∈modulus h ↔ Div l z a := by
  rw [modulus,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b,e⟩
    exact ⟨b,b.property,congrArg Subtype.val e⟩
  rintro ⟨b,m,e⟩
  exact ⟨⟨b,m⟩,Subtype.ext e⟩

lemma maximal (h : LargePrime l z) : (modulus h).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  constructor
  · intro e
    obtain ⟨a,m,k⟩ := (divides h _).mp e
    change 1=z*a at k
    rw [←inv_eq_of_mul_eq_one_right k.symm] at m
    exact h.nonunit m
  intro J v f n t
  rcases h.cases v v.property with i|⟨a,b,g,k,e⟩
  · exact (n ((divides h v).mpr i)).elim
  have r : (⟨z,h.reg⟩:regular l)∈J := f (Ideal.subset_span (Set.mem_singleton _))
  have j := add_mem (J.mul_mem_right (⟨a,g⟩:regular l) r) (J.mul_mem_right (⟨b,k⟩:regular l) t)
  exact (show (⟨z,h.reg⟩:regular l)*⟨a,g⟩+v*⟨b,k⟩=1 from Subtype.ext e) ▸ j

#print axioms prime
#print axioms divides
#print axioms maximal
end
end SigmaPrimeResidue

/-! The residue field has characteristic zero and the reduction map detects regular divisibility. -/

namespace SigmaPrimeResidue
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
open SigmaGenericPair (variableAt)

variable {u : Ultrafilter ℕ} {N p h : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u}

structure Reduction (l : Tendsto N u atTop) (z : U u) (F : Type) [Field F] where
  hom : regular l →+* F
  ker : ∀ x : regular l,hom x=0 ↔ Div l z x

theorem field (h : LargePrime l z) : ∃ (F : Type) (_ : Field F) (_ : CharZero F),
    Nonempty (Reduction l z F) := by
  let := maximal h
  let := Ideal.Quotient.field (modulus h)
  let f := Ideal.Quotient.mk (modulus h)
  let g := f.comp (algebraMap (Base l) (regular l))
  refine ⟨_,inferInstance,⟨fun m n e => ?_⟩,⟨f,fun x => ?_⟩⟩
  · have w : g (m:Base l)=g (n:Base l) := by simpa only [map_natCast] using e
    exact_mod_cast g.injective w
  rw [←divides h,←Ideal.Quotient.eq_zero_iff_mem]

variable {F : Type} [Field F] (f : Reduction l z F)

def Reduction.red (f : Reduction l z F) (x : U u) : F :=
  if h : x∈regular l then f.hom ⟨x,h⟩ else 0

lemma Reduction.of_mem (a : x∈regular l) : f.red x=f.hom ⟨x,a⟩ := dite_eq_left a

lemma Reduction.zero_iff (a : x∈regular l) : f.red x=0 ↔ Div l z x := by
  rw [f.of_mem a]
  exact f.ker _

lemma Reduction.self (h : LargePrime l z) : f.red z=0 :=
  (f.zero_iff h.reg).mpr ⟨1,one_mem _,(mul_one _).symm⟩

lemma Reduction.mul (a : x∈regular l) (b : y∈regular l) : f.red (x*y)=f.red x*f.red y := by
  rw [f.of_mem (mul_mem a b),f.of_mem a,f.of_mem b,←map_mul]
  rfl

lemma Reduction.add (a : x∈regular l) (b : y∈regular l) : f.red (x+y)=f.red x+f.red y := by
  rw [f.of_mem (add_mem a b),f.of_mem a,f.of_mem b,←map_add]
  rfl

lemma Reduction.pow (a : x∈regular l) (n : ℕ) : f.red (x^n)=f.red x^n := by
  rw [f.of_mem (pow_mem a n),f.of_mem a,←map_pow]
  rfl

lemma Reduction.nat (n : ℕ) : f.red n=n := by
  rw [f.of_mem (natCast_mem _ _),←map_natCast f.hom]
  rfl

lemma Reduction.one : f.red 1=1 := by simpa using f.nat 1

#print axioms field
#print axioms Reduction.of_mem
#print axioms Reduction.zero_iff
#print axioms Reduction.self
#print axioms Reduction.mul
#print axioms Reduction.add
#print axioms Reduction.pow
#print axioms Reduction.nat
#print axioms Reduction.one
end
end SigmaPrimeResidue

/-! Cancel a relatively prime factor in a divisibility statement without dividing by it in the regular ring. -/

namespace SigmaPrimeResidue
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
open SigmaGenericPair (variableAt)

variable {u : Ultrafilter ℕ} {N p h : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u}

lemma Apart.flip (c : Apart l x y) : Apart l y x := by
  obtain ⟨a,b,h,g,t⟩ := c
  exact ⟨b,a,g,h,by rw [add_comm,t]⟩

lemma Apart.mul (a : Apart l x y) (b : Apart l x z) (t : x∈regular l)
    (p : y∈regular l) (q : z∈regular l) : Apart l x (y*z) := by
  obtain ⟨i,j,hi,hj,r⟩ := a
  obtain ⟨k,s,hk,hs,u⟩ := b
  refine ⟨i*(x*k+z*s)+y*j*k,j*s,add_mem (mul_mem hi (add_mem (mul_mem t hk) (mul_mem q hs)))
    (mul_mem (mul_mem p hj) hk),mul_mem hj hs,?_⟩
  calc
    _=(x*i+y*j)*(x*k+z*s) := by ring
    _=1 := by rw [r,u,mul_one]

lemma Apart.cancel {w : U u} (a : Apart l x y) (t : z∈regular l)
    (p : w∈regular l) (h : y*z=x*w) : Div l x z := by
  obtain ⟨i,j,hi,hj,r⟩ := a
  refine ⟨i*z+j*w,add_mem (mul_mem hi t) (mul_mem hj p),?_⟩
  linear_combination -z*r+j*h

variable {F : Type} [Field F] (f : Reduction l z F)

lemma Reduction.nonzero (h : LargePrime l z) (a : Apart l z x) (t : x∈regular l) :
    f.red x≠0 := by
  obtain ⟨i,j,p,q,e⟩ := a
  have w := congrArg f.red e
  rw [f.add (mul_mem h.reg p) (mul_mem t q),f.mul h.reg p,f.mul t q,f.self h,f.one] at w
  intro g
  simp [g] at w

#print axioms Apart.flip
#print axioms Apart.mul
#print axioms Apart.cancel
#print axioms Reduction.nonzero
end
end SigmaPrimeResidue
