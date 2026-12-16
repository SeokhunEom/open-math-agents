import SigmaPoissonAll

/-! The three coefficients of a linear motion on the cubic transition. -/

namespace SigmaNoTranslation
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
open SigmaBracketBound (Partial axes axes_exist)
open SigmaResidueRatio (eval_sum sumOf lin cycl)
open SigmaPoisson (ham)
open SigmaSmallField (Slim)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {i j k m : U u}

structure Translation (D : Derivation ℚ (U u) (U u)) (q a r b : U u) : Prop where
  q0 : D (D q)=0
  a0 : D (D a)=0
  r0 : D (D r)=0
  b0 : D (D b)=0

lemma first (D : Derivation ℚ (U u) (U u)) (e : b*r^2+1=(a+1)*(q^2+q+1)) :
    (a+1)*(2*q+1)*D q+(q^2+q+1)*D a=r^2*D b+2*b*r*D r := motion D e

lemma two (D : Derivation ℚ (U u) (U u)) : D 2=0 := by
  rw [show (2:U u)=1+1 by norm_num,map_add,Derivation.map_one_eq_zero,zero_add]

lemma second (s : Translation D q a r b) (e : b*r^2+1=(a+1)*(q^2+q+1)) :
    (a+1)*(D q)^2+(2*q+1)*D q*D a=2*r*D r*D b+b*(D r)^2 := by
  have h := congrArg D (first D e)
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
    two D,smul_eq_mul,nsmul_eq_mul,s.q0,s.a0,s.r0,s.b0] at h
  linear_combination h/2

lemma third (s : Translation D q a r b) (e : b*r^2+1=(a+1)*(q^2+q+1)) :
    (D q)^2*D a=(D r)^2*D b := by
  have h := congrArg D (second s e)
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
    two D,smul_eq_mul,nsmul_eq_mul,s.q0,s.a0,s.r0,s.b0] at h
  linear_combination h/3

#print axioms first
#print axioms two
#print axioms second
#print axioms third
end
end SigmaNoTranslation

/-! When the square prime does not move, the other two input coordinates cannot translate. -/

namespace SigmaNoTranslation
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
open SigmaBracketBound (Partial axes axes_exist)
open SigmaResidueRatio (eval_sum sumOf lin cycl)
open SigmaPoisson (ham)
open SigmaSmallField (Slim)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {i j k m : U u}

lemma fixed (s : Space l K q a r b z c) (h : Translation D q a r b)
    (v : a+1≠0) (g : D r=0) (m : D a∈Base l) (n : D b∈Base l) :
    D q=0 ∧ D a=0 := by
  have o := third h s.e
  have t := second h s.e
  rw [g,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at o
  have e : D q=0 := by
    by_contra p
    have u := (mul_eq_zero.mp o).resolve_left (pow_ne_zero 2 p)
    apply mul_ne_zero v (pow_ne_zero 2 p)
    simpa [u,g] using t
  refine ⟨e,?_⟩
  have j := first D s.e
  rw [e,g,mul_zero,mul_zero,add_zero,zero_add,sq r,mul_assoc r r] at j
  have a' := (grade_zero.mpr m).1
  have b' := (grade_zero.mpr n).1
  obtain ⟨x,k,y⟩ := s.rq.cancel a' (mul_mem s.hr.reg b') j
  by_contra w
  apply s.hr.nonunit
  have f := mul_mem k (grade_zero.mpr ((Base l).inv_mem m)).1
  have i : x*(D a)⁻¹=r⁻¹ := by
    apply mul_left_cancel₀ s.hr.nz
    rw [←mul_assoc,←y,mul_inv_cancel₀ w,mul_inv_cancel₀ s.hr.nz]
  rwa [←i]

#print axioms fixed
end
end SigmaNoTranslation

/-! Move the parameter to the double root at which the translated square prime vanishes. -/

namespace SigmaNoTranslation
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
open SigmaBracketBound (Partial axes axes_exist)
open SigmaResidueRatio (eval_sum sumOf lin cycl)
open SigmaPoisson (ham)
open SigmaSmallField (Slim)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {i j k m : U u}

lemma origin (h : Translation D q a r b) (e : b*r^2+1=(a+1)*(q^2+q+1)) (g : D r=1) :
    (a-D a*r+1)*cycl (q-D q*r)=1 ∧
    (a-D a*r+1)*lin (q-D q*r)*D q+cycl (q-D q*r)*D a=0 := by
  have k := first D e
  have u := second h e
  have v := third h e
  rw [g] at k u v
  unfold cycl lin
  constructor
  · linear_combination -e-r*k+r^2*u-r^3*v
  linear_combination k-2*r*u+3*r^2*v

lemma root_small (p : (a+1)*cycl q=1)
    (h : (a+1)*lin q*i+cycl q*j=0) (u : i∈Base l) (v : j∈Base l)
    (n : i≠0 ∨ j≠0) : q∈Base l ∧ a∈Base l := by
  have k : q∈Base l := by
    by_contra e
    have g : Transcendental (Base l) q := by
      intro f
      obtain ⟨y,rfl⟩ := SigmaLookup.base_closed f
      exact e y.property
    have m : sumOf i j q=0 := by
      unfold sumOf
      linear_combination cycl q*h-lin q*i*p
    obtain ⟨r,s⟩ := eval_sum g (a:=⟨i,u⟩) (b:=⟨j,v⟩) m
    exact n.elim (fun w => w (congrArg Subtype.val r)) (fun w => w (congrArg Subtype.val s))
  have w : cycl q∈Base l := add_mem (add_mem (pow_mem k _) k) (one_mem _)
  have t := (Base l).inv_mem w
  rw [inv_eq_of_mul_eq_one_left p] at t
  exact ⟨k,by simpa using sub_mem t (one_mem (Base l))⟩

#print axioms origin
#print axioms root_small
end
end SigmaNoTranslation

/-! Independent inputs cannot both differ from multiples of one coordinate by quantities of negligible height. -/

namespace SigmaNoTranslation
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
open SigmaBracketBound (Partial axes axes_exist)
open SigmaResidueRatio (eval_sum sumOf lin cycl)
open SigmaPoisson (ham)
open SigmaSmallField (Slim)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {i j k m : U u}

abbrev input {L : Type} (q a : L) : Bool → L := fun j => if j then q else a

lemma small_zero (P : Partial l) (m : x∈Base l) : P x=0 := P.map_algebraMap (⟨x,m⟩:Base l)

lemma nonzero (p : AlgebraicIndependent (Base l) (input q a)) : a+1≠0 := by
  obtain ⟨P,Q,g,_⟩ := axes_exist p
  have h : Q a=1 := g.2.2.2
  intro e
  have w := congrArg Q e
  rw [map_add,h,Derivation.map_one_eq_zero,add_zero,map_zero] at w
  exact one_ne_zero w

lemma affine (p : AlgebraicIndependent (Base l) (input q a))
    (u : i∈Base l) (v : j∈Base l) (h : q-i*r∈Base l) (g : a-j*r∈Base l) : False := by
  obtain ⟨P,Q,t,_⟩ := axes_exist p
  have k (F : Partial l) {x y : U _} (s : y∈Base l) (w : x-y*r∈Base l) :
      F x=y*F r := by
    have e := small_zero F w
    rw [map_sub,Derivation.leibniz,small_zero F s,smul_zero,add_zero,smul_eq_mul] at e
    exact sub_eq_zero.mp e
  have qr : P q=1 := t.1
  have ar : P a=0 := t.2.1
  have ax : Q a=1 := t.2.2.2
  have r0 : P r≠0 := right_ne_zero_of_mul ((k P u h).symm.trans qr ▸ one_ne_zero)
  have j0 : j≠0 := left_ne_zero_of_mul ((k Q v g).symm.trans ax ▸ one_ne_zero)
  exact mul_ne_zero j0 r0 ((k P v g).symm.trans ar)

#print axioms small_zero
#print axioms nonzero
#print axioms affine
end
end SigmaNoTranslation

/-! Normalize any motion with a nonstationary square prime to unit speed. The double root argument then contradicts independence. -/

namespace SigmaNoTranslation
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
open SigmaBracketBound (Partial axes axes_exist)
open SigmaResidueRatio (eval_sum sumOf lin cycl)
open SigmaPoisson (ham)
open SigmaSmallField (Slim)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {i j k m : U u}

lemma translation (s : Space l K q a r b z c) (p : AlgebraicIndependent (Base l) (input q a))
    (g : ∀ x∈Ground l K,D x=0) (i : D q∈Ground l K) (j : D a∈Ground l K)
    (k : D r∈Ground l K) (m : D b∈Ground l K) : D q=0 ∧ D a=0 := by
  by_cases n : D r=0
  · exact fixed s ⟨g _ i,g _ j,g _ k,g _ m⟩ (nonzero p) n j.2 m.2
  let δ := (D r)⁻¹ • D
  have d : δ r=1 := inv_mul_cancel₀ n
  have e (x : U _) (h : D x∈Ground l K) : δ x∈Ground l K :=
    mul_mem ((Ground l K).inv_mem k) h
  have z (x : U _) (h : D x∈Ground l K) : δ (δ x)=0 := by
    change (D r)⁻¹*D (δ x)=0
    rw [g _ (e x h),mul_zero]
  have t : Translation δ q a r b := ⟨z _ i,z _ j,z _ k,z _ m⟩
  have w (x) (x0 : δ x=0) : D x=0 := (mul_eq_zero.mp (show (D r)⁻¹*D x=0 from x0)).resolve_left
    (inv_ne_zero n)
  by_contra u
  have v : δ q≠0 ∨ δ a≠0 := by
    by_contra! f
    exact u ⟨w _ f.1,w _ f.2⟩
  obtain ⟨f,y⟩ := origin t s.e d
  obtain ⟨lq,la⟩ := root_small f y (e _ i).2 (e _ j).2 v
  exact affine p (e _ i).2 (e _ j).2 lq la

lemma stationary (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (p : ¬Full l K) (ai : AlgebraicIndependent (Base l) (input q a)) (v : x∈Ground l K) :
    D x=0 ∧ E x=0 := by
  obtain ⟨i,j⟩ := translation s ai (fun _ g => SigmaPoisson.annihilate s h p v g)
    (SigmaPoisson.translate s h p v s.ql) (SigmaPoisson.translate s h p v s.al)
    (SigmaPoisson.translate s h p v s.rl) (SigmaPoisson.translate s h p v s.bl)
  rw [SigmaPoisson.skew,SigmaPoisson.at_q s h,neg_eq_zero] at i
  rw [SigmaPoisson.skew,SigmaPoisson.at_a s h,neg_neg] at j
  exact ⟨j,i⟩

#print axioms translation
#print axioms stationary
end
end SigmaNoTranslation
