import SigmaResidueCountAll

/-! Use the ordinary determinant on an ordered triple of derivations. -/

namespace SigmaNormalized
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

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

abbrev det3 (D E G : Derivation ℚ (U u) (U u)) (x y w : U u) :=
  ordinary ![D,E,G] ![x,y,w]

lemma expand :
    det3 D E G x y w = D x*(E y*G w-E w*G y) + D y*(E w*G x-E x*G w) +
      D w*(E x*G y-E y*G x) := by
  have e : det3 D E G x y w=(Matrix.of fun i j => (![D,E,G] i) (![x,y,w] j)).det := by
    unfold det3 ordinary
    congr 1
  rw [e,Matrix.det_fin_three]
  norm_num
  ring

lemma middle : cross ![D,E,G] 1 r q a=det3 D E G q a r := by
  rw [cross_apply,cyclic (x:=a) (y:=r) (w:=q),form,one_mul]

#print axioms expand
#print axioms middle
end
end SigmaNormalized

/-! Differentiating the two state identities with the first and third coordinates fixed. -/

namespace SigmaNormalized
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

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

lemma prices (D E G : Derivation ℚ (U u) (U u))
    (e : b*r^2+1=(a+1)*(q^2+q+1)) (t : c*z^2+1=(b+1)*(r^2+r+1)) :
    (q^2+q+1)*det3 D E G q a r=r^2*det3 D E G q b r ∧
    (r^2+r+1)*det3 D E G q b r=z*(z*det3 D E G q c r+2*c*det3 D E G q z r) := by
  have h := congrArg (cross ![D,E,G] 1 r q) e
  have j := congrArg (cross ![D,E,G] 1 r q) t
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,cross_left,cross_right,middle] at h j
  constructor
  · linear_combination -h
  linear_combination -j

lemma cancel (hr : LargePrime l r)
    (rq : Apart l r (q^2+q+1)) (zq : Apart l z (q^2+q+1)) (zr : Apart l z (r^2+r+1))
    (e : (q^2+q+1)*x=r^2*y) (t : (r^2+r+1)*y=z*w)
    (hq : q∈regular l) (hx : x∈regular l) (hy : y∈regular l) (hw : w∈regular l) :
    SigmaPrimeResidue.Div l (r^2*z) x := by
  have h : Apart l (r^2) (q^2+q+1) := by
    rw [sq]
    exact (rq.flip.mul rq.flip (phi_reg hq) hr.reg hr.reg).flip
  obtain ⟨s,i,u⟩ := h.cancel hx hy e
  obtain ⟨d,j,v⟩ := zr.cancel hy hw t
  rw [u,mul_left_comm] at e
  have g := mul_left_cancel₀ (pow_ne_zero 2 hr.nz) e
  obtain ⟨a,n,k⟩ := zq.cancel i j (g.trans v)
  exact ⟨a,n,by rw [u,k,mul_assoc]⟩

#print axioms prices
#print axioms cancel
end
end SigmaNormalized

/-! The data at one row of a chain, in a common intermediate field. -/

namespace SigmaNormalized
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

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

structure Point (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u))
    (x : U u) : Prop where
  mem : x∈K
  grade : Grade l x 1

structure Space (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u))
    (q a r b z c : U u) : Prop where
  ql : Point l K q
  al : Point l K a
  rl : Point l K r
  bl : Point l K b
  zl : Point l K z
  cl : Point l K c
  hr : LargePrime l r
  hz : LargePrime l z
  rq : Apart l r (q^2+q+1)
  zq : Apart l z (q^2+q+1)
  zr : Apart l z (r^2+r+1)
  e : b*r^2+1=(a+1)*(q^2+q+1)
  t : c*z^2+1=(b+1)*(r^2+r+1)
  root : Hull ![q,a,r]=K
  cover : ∃ d,Covered l ![q,a,r] d (r^2*z)

abbrev Ground (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u)) :=
  K.toSubfield ⊓ Base l

lemma Point.act (m : Point l K x) (h : Safe l K D) : Point l K (D x) :=
  ⟨h.stable _ m.mem,h.grade _ m.mem _ m.grade⟩

lemma Point.reg (m : Point l K x) : x∈regular l := m.grade.1

lemma price3 (h : Safe l K D) (j : Safe l K E) (k : Safe l K G) (t : Point l K x)
    (s : Point l K y) (m : Point l K w) : Grade l (det3 D E G x y w) 3 := by
  rw [expand]
  have cell {i j k s t : U u} (a : Grade l i 1) (b : Grade l j 1) (c : Grade l k 1)
      (d : Grade l s 1) (e : Grade l t 1) : Grade l (i*(j*k-s*t)) 3 :=
    combine (m:=1) (n:=2) a (smaller (combine (m:=1) (n:=1) b c) (combine (m:=1) (n:=1) d e))
  exact plus (plus
    (cell (t.act h).grade (s.act j).grade (m.act k).grade (m.act j).grade (s.act k).grade)
    (cell (s.act h).grade (m.act j).grade (t.act k).grade (t.act j).grade (m.act k).grade))
    (cell (m.act h).grade (t.act j).grade (s.act k).grade (s.act j).grade (t.act k).grade)

lemma member3 (h : Safe l K D) (j : Safe l K E) (k : Safe l K G) (t : x∈K)
    (s : y∈K) (m : w∈K) : det3 D E G x y w∈K := by
  rw [expand]
  exact add_mem (add_mem
    (mul_mem (h.stable _ t) (sub_mem (mul_mem (j.stable _ s) (k.stable _ m))
      (mul_mem (j.stable _ m) (k.stable _ s))))
    (mul_mem (h.stable _ s) (sub_mem (mul_mem (j.stable _ m) (k.stable _ t))
      (mul_mem (j.stable _ t) (k.stable _ m)))))
    (mul_mem (h.stable _ m) (sub_mem (mul_mem (j.stable _ t) (k.stable _ s))
      (mul_mem (j.stable _ s) (k.stable _ t))))

#print axioms Point.act
#print axioms Point.reg
#print axioms price3
#print axioms member3
end
end SigmaNormalized

/-! The normalized determinant of three filtration-preserving derivations has degree zero. -/

namespace SigmaNormalized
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

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}

variable (s : Space l K q a r b z c)

lemma lower3 (hr : LargePrime l r) (hz : LargePrime l z) (e : x=r^2*z*y)
    (bx : Grade l x 3) (by' : y∈regular l) : Grade l y 0 := by
  rw [e,sq,mul_assoc,mul_assoc] at bx
  exact hz.lower _ 0 (hr.lower _ 1 (hr.lower _ 2 bx
    (mul_mem hr.reg (mul_mem hz.reg by'))) (mul_mem hz.reg by')) by'

def value (q a r z : U u) (D E G : Derivation ℚ (U u) (U u)) :=
  det3 D E G q a r/(r^2*z)

include s in
theorem normalized (h : Safe l K D) (j : Safe l K E) (k : Safe l K G) :
    value q a r z D E G∈Ground l K := by
  have i := price3 h j k s.ql s.al s.rl
  have o := price3 h j k s.ql s.bl s.rl
  have p := price3 h j k s.ql s.zl s.rl
  have t := price3 h j k s.ql s.cl s.rl
  obtain ⟨e,g⟩ := prices D E G s.e s.t
  have w : 2*c∈regular l := mul_mem (by norm_num : (2:U _)∈regular l) s.cl.reg
  obtain ⟨d,m,f⟩ := cancel s.hr s.rq s.zq s.zr e g s.ql.reg i.1 o.1
    (add_mem (mul_mem s.hz.reg t.1) (mul_mem w p.1))
  change value q a r z D E G∈K ∧ value q a r z D E G∈Base l
  refine ⟨div_mem (member3 h j k s.ql.mem s.al.mem s.rl.mem)
    (mul_mem (pow_mem s.rl.mem 2) s.zl.mem),?_⟩
  rw [value,f,mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ s.hr.nz) s.hz.nz)]
  exact grade_zero.mp (lower3 s.hr s.hz f i m)

include s in
lemma recover (D E G : Derivation ℚ (U u) (U u)) :
    det3 D E G q a r=r^2*z*value q a r z D E G := by
  rw [value,mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero _ s.hr.nz) s.hz.nz)]

#print axioms lower3
#print axioms normalized
#print axioms recover
end
end SigmaNormalized
