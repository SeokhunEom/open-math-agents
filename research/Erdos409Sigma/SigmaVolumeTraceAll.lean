import SigmaDivergenceAll

/-! Compute the trace of the volume derivative in the original three coordinates. -/

namespace SigmaVolumeTrace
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
open SigmaDivergence (divergence change_apply)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {d : Fin 3 → Derivation ℚ (U u) (U u)} {g t : U u}

lemma expand_volume (h : Coordinates ![q,a,r] d) (g x y w : U u) :
    cross d g r q a=g ∧ cross d g r q x=g*d 1 x ∧
    cross d g y q a=g*d 2 y ∧ cross d g r w a=g*d 0 w := by
  have dq0 : d 0 q=1 := by simpa using h.dual 0 0
  have dq1 : d 1 q=0 := by simpa using h.dual 1 0
  have dq2 : d 2 q=0 := by simpa using h.dual 2 0
  have da0 : d 0 a=0 := by simpa using h.dual 0 1
  have da1 : d 1 a=1 := by simpa using h.dual 1 1
  have da2 : d 2 a=0 := by simpa using h.dual 2 1
  have dr0 : d 0 r=0 := by simpa using h.dual 0 2
  have dr1 : d 1 r=0 := by simpa using h.dual 1 2
  have dr2 : d 2 r=1 := by simpa using h.dual 2 2
  simp [cross,dq0,dq1,dq2,da0,
    da1,da2,dr0,dr1,dr2]

lemma expansion (s : Space l K q a r b z c) (h : Coordinates ![q,a,r] d)
    (D : Derivation ℚ (U u) (U u)) (m : x∈K) :
    D x=D q*d 0 x+D a*d 1 x+D r*d 2 x := by
  have dq0 : d 0 q=1 := by simpa using h.dual 0 0
  have dq1 : d 1 q=0 := by simpa using h.dual 1 0
  have dq2 : d 2 q=0 := by simpa using h.dual 2 0
  have da0 : d 0 a=0 := by simpa using h.dual 0 1
  have da1 : d 1 a=1 := by simpa using h.dual 1 1
  have da2 : d 2 a=0 := by simpa using h.dual 2 1
  have dr0 : d 0 r=0 := by simpa using h.dual 0 2
  have dr1 : d 1 r=0 := by simpa using h.dual 1 2
  have dr2 : d 2 r=1 := by simpa using h.dual 2 2
  change D x=(D q • d 0+D a • d 1+D r • d 2) x
  apply agree s _ _ _ m <;>
    simp [dq0,dq1,dq2,da0,da1,da2,dr0,dr1,dr2]

lemma trace (h : Covered l ![q,a,r] d (r^2*z)) (D : Derivation ℚ (U u) (U u)) :
    divergence d q a r z D=d 0 (D q)+d 1 (D a)+d 2 (D r)-D (r^2*z)/(r^2*z) := by
  obtain ⟨i,j,k,t⟩ := expand_volume h.1 (r^2*z) (D a) (D r) (D q)
  rw [divergence,change_apply,i,j,k,t]
  have e := h.2.2.1
  rw [div_eq_iff e,sub_mul,div_mul_cancel₀ _ e]
  ring

#print axioms expand_volume
#print axioms expansion
#print axioms trace
end
end SigmaVolumeTrace

/-! A product rule and subtraction for divergence. Only the scalar in the product rule must belong to the field. -/

namespace SigmaVolumeTrace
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
open SigmaDivergence (divergence change_apply)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {d : Fin 3 → Derivation ℚ (U u) (U u)} {g t : U u}

lemma sub (h : Covered l ![q,a,r] d (r^2*z)) (D E : Derivation ℚ (U u) (U u)) :
    divergence d q a r z (D-E)=divergence d q a r z D-divergence d q a r z E := by
  rw [trace h,trace h,trace h]
  simp only [Derivation.sub_apply,map_sub]
  ring

lemma mul (s : Space l K q a r b z c) (h : Covered l ![q,a,r] d (r^2*z))
    (D : Derivation ℚ (U u) (U u)) (m : x∈K) :
    divergence d q a r z (x • D)=x*divergence d q a r z D+D x := by
  rw [trace h,trace h,expansion s h.1 D m]
  simp only [Derivation.smul_apply,smul_eq_mul,Derivation.leibniz]
  ring

lemma scale_ham (n : r≠0) (D E : Derivation ℚ (U u) (U u)) (x : U u) :
    r • ham D E r x=D x • E-E x • D := by
  unfold ham
  rw [smul_sub,smul_smul,smul_smul,mul_div_cancel₀ _ n,mul_div_cancel₀ _ n]

#print axioms sub
#print axioms mul
#print axioms scale_ham
end
end SigmaVolumeTrace

/-! The divergence of a Hamiltonian is a derivation. The commutator term cancels the derivative of r. -/

namespace SigmaVolumeTrace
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
open SigmaDivergence (divergence change_apply)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {d : Fin 3 → Derivation ℚ (U u) (U u)} {g t : U u}

def modular (d : Fin 3 → Derivation ℚ (U u) (U u)) (q a r z : U u)
    (D E : Derivation ℚ (U u) (U u)) :=
  r⁻¹ • (divergence d q a r z E • D-divergence d q a r z D • E)

lemma modular_apply (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (p : ¬Full l K) (k : Covered l ![q,a,r] d (r^2*z)) (m : x∈K) :
    modular d q a r z D E x=divergence d q a r z (ham D E r x) := by
  have e := mul s k (ham D E r x) s.rl.mem
  rw [scale_ham s.hr.nz,sub k,mul s k E (h.left.stable _ m),
    mul s k D (h.right.stable _ m),SigmaPoisson.skew,SigmaPoisson.at_r s h p m] at e
  change _=r*divergence d q a r z (ham D E r x)+ -(D (E x)-E (D x)) at e
  simp only [modular,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ s.hr.nz
  rw [mul_inv_cancel_left₀ s.hr.nz]
  linear_combination e

lemma modular_zero (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (Dq : modular d q a r z D E q=0) (Da : modular d q a r z D E a=0) :
    modular d q a r z D E x=0 := by
  simp [modular,h.dq,h.eq,h.da,h.ea,s.hr.nz] at Dq Da
  simp [modular,Dq,Da]

#print axioms modular_apply
#print axioms modular_zero
end
end SigmaVolumeTrace

/-! The modular derivation is a translation on four prime coordinates. Rigidity therefore makes every Hamiltonian divergence vanish. -/

namespace SigmaVolumeTrace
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
open SigmaDivergence (divergence change_apply)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {d : Fin 3 → Derivation ℚ (U u) (U u)} {g t : U u}

theorem zero (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (t : Space l K r b z c v f) (k : Frame l K r b z G H) (p : ¬Full l K)
    (w : Rigid l K) (g : AlgebraicIndependent (Base l) (SigmaNoTranslation.input q a))
    (j : Covered l ![q,a,r] d (r^2*z)) (m : x∈K) :
    divergence d q a r z (ham D E r x)=0 := by
  obtain ⟨u₁,u₂,u₃,u₄⟩ := SigmaScaling.preserves s h t k p w
  let T := modular d q a r z D E
  have a' {y} (n : y∈K) (e : Safe l K (ham D E r y)) : T y∈Ground l K := by
    unfold T
    rw [modular_apply s h p j n]
    exact SigmaDivergence.small s j e
  obtain ⟨i,v'⟩ := SigmaNoTranslation.translation s g (fun _ => w.kill T)
    (a' s.ql.mem u₁) (a' s.al.mem u₂) (a' s.rl.mem u₃) (a' s.bl.mem u₄)
  rw [←modular_apply s h p j m]
  exact modular_zero s h i v'

#print axioms zero
end
end SigmaVolumeTrace
