import SigmaScalingAll

/-! Differentiate the scaled volume with two entries fixed. Its negative Lie derivative is again alternating. -/

namespace SigmaDivergence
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
open SigmaPoisson (ham point)
open SigmaConstantField (Rigid)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {d : Fin 3 → Derivation ℚ (U u) (U u)} {g t : U u}

def change (d : Fin 3 → Derivation ℚ (U u) (U u)) (g : U u)
    (D : Derivation ℚ (U u) (U u)) (r q : U u) :=
  ⁅cross d g r q,D⁆ + cross d g (D r) q + cross d g r (D q)

lemma change_apply : change d g D r q x=
    cross d g r q (D x)-D (cross d g r q x)+
    cross d g (D r) q x+cross d g r (D q) x := rfl

lemma vanish (d : Fin 3 → Derivation ℚ (U u) (U u)) (g : U u)
    (D : Derivation ℚ (U u) (U u)) (q r : U u) :
    change d g D r q r=0 ∧ change d g D r q q=0 := by
  rw [change_apply,change_apply,cross_left,cross_right,cross_left,cross_right,map_zero]
  simp only [cross,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
  constructor <;> ring

lemma price (d : Fin 3 → Derivation ℚ (U u) (U u)) (g : U u)
    (D : Derivation ℚ (U u) (U u))
    (e : b*r^2+1=(a+1)*(q^2+q+1)) (t : c*z^2+1=(b+1)*(r^2+r+1)) :
    (q^2+q+1)*change d g D r q a=r^2*change d g D r q b ∧
    (r^2+r+1)*change d g D r q b=z*(z*change d g D r q c+2*c*change d g D r q z) := by
  obtain ⟨i,j⟩ := vanish d g D q r
  have h := congrArg (change d g D r q) e
  have k := congrArg (change d g D r q) t
  simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,i,j] at h k
  constructor
  · linear_combination -h
  linear_combination -k

#print axioms change_apply
#print axioms vanish
#print axioms price
end
end SigmaDivergence

/-! The volume and its Lie derivative on three points have grade at most three. -/

namespace SigmaDivergence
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
open SigmaPoisson (ham point)
open SigmaConstantField (Rigid)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {d : Fin 3 → Derivation ℚ (U u) (U u)} {g t : U u}

lemma stable_axes (s : Space l K q a r b z c) (h : Coordinates ![q,a,r] d)
    (i : Fin 3) (m : x∈K) : d i x∈K := by
  rw [←s.root] at m ⊢
  refine SigmaIntersection.stable ?_ m
  intro j
  rw [h.dual]
  split
  · exact one_mem _
  exact zero_mem _

lemma enclosed (s : Space l K q a r b z c) (h : Coordinates ![q,a,r] d)
    (p : x∈K) (m : y∈K) (n : w∈K) : cross d (r^2*z) y w x∈K := by
  have g := mul_mem (pow_mem s.rl.mem 2) s.zl.mem
  simp only [cross,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
  have j (i k : Fin 3) := mul_mem g (sub_mem
    (mul_mem (stable_axes s h i m) (stable_axes s h k n))
    (mul_mem (stable_axes s h k m) (stable_axes s h i n)))
  exact add_mem (add_mem (mul_mem (j 1 2) (stable_axes s h 0 p))
    (mul_mem (j 2 0) (stable_axes s h 1 p))) (mul_mem (j 0 1) (stable_axes s h 2 p))

lemma bound (s : Space l K q a r b z c) (h : Covered l ![q,a,r] d g)
    (p : Point l K x) (m : Point l K y) (n : Point l K w) :
    Grade l (cross d g y w x) 3 := by
  rw [cross_apply,form]
  have k : ∑ _i : Fin 3,(1:ℕ)=3 := by simp
  conv => rhs; rw [←k]
  apply h.grade (w:=fun _ => 1)
  · intro i
    rw [s.root]
    fin_cases i
    · exact p.mem
    · exact m.mem
    exact n.mem
  intro i
  fin_cases i
  · exact p.grade
  · exact m.grade
  exact n.grade

lemma price_bound (s : Space l K q a r b z c) (h : Covered l ![q,a,r] d (r^2*z))
    (e : Safe l K D) (p : Point l K x) :
    change d (r^2*z) D r q x∈K ∧ Grade l (change d (r^2*z) D r q x) 3 := by
  have v := enclosed s h.1 p.mem s.rl.mem s.ql.mem
  rw [change_apply]
  exact ⟨add_mem (add_mem (sub_mem (enclosed s h.1 (p.act e).mem s.rl.mem s.ql.mem)
    (e.stable _ v)) (enclosed s h.1 p.mem (s.rl.act e).mem s.ql.mem))
    (enclosed s h.1 p.mem s.rl.mem (s.ql.act e).mem),
    plus (plus (smaller (bound s h (p.act e) s.rl s.ql)
      (e.grade _ v _ (bound s h p s.rl s.ql))) (bound s h p (s.rl.act e) s.ql))
      (bound s h p s.rl (s.ql.act e))⟩

#print axioms stable_axes
#print axioms enclosed
#print axioms bound
#print axioms price_bound
end
end SigmaDivergence

/-! The divergence for the volume density 1/(r²z) is a small coefficient for every derivation preserving the filtration. -/

namespace SigmaDivergence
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
open SigmaPoisson (ham point)
open SigmaConstantField (Rigid)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {d : Fin 3 → Derivation ℚ (U u) (U u)} {g t : U u}

def divergence (d : Fin 3 → Derivation ℚ (U u) (U u))
    (q a r z : U u) (D : Derivation ℚ (U u) (U u)) :=
  change d (r^2*z) D r q a/(r^2*z)

theorem small (s : Space l K q a r b z c) (h : Covered l ![q,a,r] d (r^2*z))
    (j : Safe l K D) : divergence d q a r z D∈Ground l K := by
  have i := price_bound s h j s.al
  have o := price_bound s h j s.bl
  have p := price_bound s h j s.zl
  have t := price_bound s h j s.cl
  obtain ⟨e,k⟩ := price d (r^2*z) D s.e s.t
  have w : 2*c∈regular l := mul_mem (by norm_num : (2:U _)∈regular l) s.cl.reg
  obtain ⟨y,m,f⟩ := cancel s.hr s.rq s.zq s.zr e k s.ql.reg i.2.1 o.2.1
    (add_mem (mul_mem s.hz.reg t.2.1) (mul_mem w p.2.1))
  change divergence d q a r z D∈K ∧ divergence d q a r z D∈Base l
  refine ⟨div_mem i.1 (mul_mem (pow_mem s.rl.mem 2) s.zl.mem),?_⟩
  rw [divergence,f,mul_div_cancel_left₀ _ h.2.2.1]
  exact grade_zero.mp (lower3 s.hr s.hz f i.2 m)

#print axioms small
end
end SigmaDivergence
