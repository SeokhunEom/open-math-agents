import SigmaNormalizedAll

/-! Two normalized coordinate directions detect a third direction independently of the choice of generators. -/

namespace SigmaFirstFrame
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

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

structure Frame (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u))
    (q a r : U u) (D E : Derivation ℚ (U u) (U u)) : Prop where
  left : Safe l K D
  right : Safe l K E
  dq : D q=r
  da : D a=0
  eq : E q=0
  ea : E a=r

def Full (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u)) :=
  ∃ D E G : Derivation ℚ (U u) (U u),Safe l K D ∧ Safe l K E ∧ Safe l K G ∧
    ∃ x y w : U u,x∈K ∧ y∈K ∧ w∈K ∧ det3 D E G x y w≠0

lemma agree (s : Space l K q a r b z c)
    (p : D q=E q) (t : D a=E a) (k : D r=E r) (m : x∈K) : D x=E x := by
  rw [←s.root] at m
  apply deriv_eq_of_isAlgebraic_adjoin (mem_acl.mp m)
  rintro _ ⟨j,rfl⟩
  fin_cases j
  · exact p
  · exact t
  exact k

lemma plane (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (p : det3 D E H q a r=0) (m : x∈K) :
    r*H x=H q*D x+H a*E x := by
  have j : r*H r=H q*D r+H a*E r := by
    rw [expand,h.dq,h.eq,h.da,h.ea] at p
    apply mul_left_cancel₀ s.hr.nz
    linear_combination p
  change (r • H) x=(H q • D+H a • E) x
  apply agree s _ _ _ m
  · simp [h.dq,h.eq,mul_comm]
  · simp [h.da,h.ea,mul_comm]
  exact j

#print axioms agree
#print axioms plane
end
end SigmaFirstFrame

/-! Full rank can be tested on the two prescribed directions and one additional derivation. -/

namespace SigmaFirstFrame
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

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

lemma flat (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (p : ¬Full l K) (g : Safe l K G) (m : x∈K) :
    r*G x=G q*D x+G a*E x := by
  apply plane s h _ m
  by_contra e
  exact p ⟨D,E,G,h.left,h.right,g,q,a,r,s.ql.mem,s.al.mem,s.rl.mem,e⟩

set_option maxHeartbeats 600000 in
lemma extends_pair (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (p : Full l K) :
    ∃ G,Safe l K G ∧ det3 D E G q a r≠0 := by
  by_contra! e
  obtain ⟨X,Y,Z,hx,hy,hz,x,y,z',m,n,k,u⟩ := p
  have w {H} (g : Safe l K H) (t : U _) (a' : t∈K) :
      H t=(H q*D t+H a*E t)/r :=
    (eq_div_iff s.hr.nz).mpr ((mul_comm _ _).trans (plane s h (e H g) a'))
  apply u
  rw [expand,w hx x m,w hx y n,w hx z' k,w hy x m,w hy y n,w hy z' k,
    w hz x m,w hz y n,w hz z' k]
  ring

lemma comm_q (h : Frame l K q a r D E) : ⁅D,E⁆ q= -E r := by
  change D (E q)-E (D q)=_
  rw [h.eq,h.dq,map_zero,zero_sub]

lemma comm_a (h : Frame l K q a r D E) : ⁅D,E⁆ a=D r := by
  change D (E a)-E (D a)=_
  rw [h.da,h.ea,map_zero,sub_zero]

lemma comm_value (h : Frame l K q a r D E) :
    det3 D E ⁅D,E⁆ q a r=r^2*⁅D,E⁆ r := by
  rw [expand,h.dq,h.da,h.eq,h.ea,comm_q h,comm_a h]
  ring

lemma comm_zero (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (p : ¬Full l K) : ⁅D,E⁆ r=0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 s.hr.nz)
  rw [←comm_value h,mul_zero]
  by_contra e
  exact p ⟨D,E,_,h.left,h.right,safe_lie h.left h.right,q,a,r,s.ql.mem,s.al.mem,s.rl.mem,e⟩

#print axioms flat
#print axioms extends_pair
#print axioms comm_q
#print axioms comm_a
#print axioms comm_value
#print axioms comm_zero
end
end SigmaFirstFrame

/-! Cramer's identity descends from the three coordinates to the entire algebraic extension. -/

namespace SigmaFirstFrame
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

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

lemma cramer (s : Space l K q a r b z c) (D E G H : Derivation ℚ (U u) (U u)) (m : x∈K) :
    det3 D E G q a r*H x=det3 H E G q a r*D x+det3 D H G q a r*E x+
      det3 D E H q a r*G x := by
  change (det3 D E G q a r • H) x=
    (det3 H E G q a r • D + det3 D H G q a r • E + det3 D E H q a r • G) x
  apply agree s _ _ _ m <;>
    simp only [Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,expand] <;> ring

lemma basis (s : Space l K q a r b z c)
    (i : Safe l K D) (j : Safe l K E) (k : Safe l K G) (n : det3 D E G q a r≠0)
    (p : Safe l K H) :
    ∃ X Y Z : U u,X∈Ground l K ∧ Y∈Ground l K ∧ Z∈Ground l K ∧
      ∀ y∈K,H y=X*D y+Y*E y+Z*G y := by
  have t := normalized s i j k
  have g := mul_ne_zero (pow_ne_zero 2 s.hr.nz) s.hz.nz
  refine ⟨_,_,_,(Ground l K).div_mem (normalized s p j k) t,
    (Ground l K).div_mem (normalized s i p k) t,(Ground l K).div_mem (normalized s i j p) t,?_⟩
  intro y m
  simp only [value,div_div_div_cancel_right₀ g]
  field_simp
  linear_combination cramer s D E G H m

lemma short (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (t : Full l K) (n : det3 D E H q a r=0) (p : Safe l K H) :
    ∃ X Y : U u,X∈Ground l K ∧ Y∈Ground l K ∧ ∀ y∈K,H y=X*D y+Y*E y := by
  obtain ⟨G,k,w⟩ := extends_pair s h t
  have v := normalized s h.left h.right k
  refine ⟨_,_,(Ground l K).div_mem (normalized s p h.right k) v,
    (Ground l K).div_mem (normalized s h.left p k) v,?_⟩
  intro y m
  have g := mul_ne_zero (pow_ne_zero 2 s.hr.nz) s.hz.nz
  simp only [value,div_div_div_cancel_right₀ g]
  field_simp
  have u := cramer s D E G H m
  rw [n] at u
  linear_combination u

#print axioms cramer
#print axioms basis
#print axioms short
end
end SigmaFirstFrame

/-! Full rank forces a relation between the two slopes at the first pair modulo the third prime. -/

namespace SigmaFirstFrame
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

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

def slope (x y : U u) := (y+1)*(2*x+1)
def phi (x : U u) := x^2+x+1

lemma motion (D : Derivation ℚ (U u) (U u)) (e : b*r^2+1=(a+1)*(q^2+q+1)) :
    slope q a*D q+phi q*D a=r^2*D b+2*b*r*D r := by
  have h := congrArg D e
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul] at h
  unfold slope phi
  linear_combination -h

lemma slopes (s : Space l K q a r b z c) (h : Frame l K q a r D E) :
    slope q a=r*D b+2*b*D r ∧ phi q=r*E b+2*b*E r := by
  have d := motion D s.e
  have e := motion E s.e
  rw [h.dq,h.da] at d
  rw [h.eq,h.ea] at e
  constructor
  · apply mul_left_cancel₀ s.hr.nz
    linear_combination d
  apply mul_left_cancel₀ s.hr.nz
  linear_combination e

lemma ground_reg (p : x∈Ground l K) : x∈regular l :=
  (regular l).algebraMap_mem ⟨_,p.2⟩

theorem overlap (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (k : Frame l K r b z G H) (t : Full l K) :
    ∃ i j : U u,i∈Ground l K ∧ j∈Ground l K ∧ (i≠0 ∨ j≠0) ∧
      SigmaPrimeResidue.Div l z (i*slope q a+j*phi q) := by
  obtain ⟨d,e⟩ := slopes s h
  by_cases n : det3 D E G q a r=0
  · obtain ⟨i,j,g,w,u⟩ := short s h t n k.left
    have o := (u _ s.rl.mem).symm.trans k.dq
    have y := (u _ s.bl.mem).symm.trans k.da
    refine ⟨i,j,g,w,?_,_,show 2*b∈regular l from mul_mem (by norm_num) s.bl.reg,?_⟩
    · by_contra! p
      exact s.hz.nz (by simpa [p.1,p.2] using o.symm)
    rw [d,e]
    linear_combination r*y+2*b*o
  obtain ⟨i,j,x,g,w,p,u⟩ := basis s h.left h.right k.left n k.right
  have o := (u _ s.rl.mem).symm.trans k.eq
  have y := (u _ s.bl.mem).symm.trans k.ea
  rw [k.dq] at o
  rw [k.da] at y
  have b2 : 2*b∈regular l := mul_mem (by norm_num) s.bl.reg
  refine ⟨i,j,g,w,?_,_,sub_mem s.hr.reg (mul_mem b2 (ground_reg p)),?_⟩
  · by_contra! a
    exact s.hz.nz (by simpa [a.1,a.2] using y.symm)
  rw [d,e]
  linear_combination r*y+2*b*o

#print axioms motion
#print axioms slopes
#print axioms ground_reg
#print axioms overlap
end
end SigmaFirstFrame
