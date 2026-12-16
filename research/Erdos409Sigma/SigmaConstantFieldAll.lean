import SigmaNoTranslationAll

/-! A single transcendental coefficient in the triple field would generate it algebraically together with the input pair. -/

namespace SigmaConstantField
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
open SigmaNoTranslation (input small_zero stationary)
open SigmaBracketBound (within jac obstruction original)
open SigmaGenericPair (pair)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {t : U u} {P Q : Partial l}

def Rigid (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u)) :=
  ∀ x∈Ground l K, IsAlgebraic ℚ x

lemma Rigid.kill (e : Rigid l K) (D : Derivation ℚ (U u) (U u)) (m : x∈Ground l K) :
    D x=0 := deriv_zero_of_isAlgebraic D (e x m)

abbrev triple (t q a : U u) := Sum.elim (fun _ : Unit => t) (input q a)

lemma field (s : Space l K q a r b z c) (h : AlgebraicIndependent (Base l) (input q a))
    (e : t∈Ground l K) (g : Transcendental ℚ t) : K=Hull (triple t q a) := by
  have ai : AlgebraicIndependent ℚ (triple t q a) :=
    ai_sum_iff.mpr ⟨algebraicIndependent_unique_type_iff.mpr g,
      SigmaSmallField.down (fun _ => e.2) h⟩
  have p : Hull (triple t q a)≤ K := by
    rw [←s.root]
    apply hull_le
    rw [s.root]
    rintro (i|(_|_))
    · exact e.1
    · exact s.al.mem
    exact s.ql.mem
  apply le_antisymm _ p
  intro x m
  by_contra n
  have k := grows ai n
  rw [←s.root] at p m
  have v := dimension k (y:=![q,a,r]) (by
    rintro (j|j)
    · exact p (axis _ j)
    exact m)
  simp at v

lemma subset (e : t∈Ground l K) :
    Set.range (triple t q a) ⊆ (Base l : Set (U u)) ∪ Set.range (input q a) := by
  rintro _ ⟨(i|j),rfl⟩
  · exact Or.inl e.2
  exact Or.inr ⟨j,rfl⟩

#print axioms Rigid.kill
#print axioms field
#print axioms subset
end
end SigmaConstantField

/-! Compare the two normalized directions with ordinary partials over the entire field of small coefficients. -/

namespace SigmaConstantField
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
open SigmaNoTranslation (input small_zero stationary)
open SigmaBracketBound (within jac obstruction original)
open SigmaGenericPair (pair)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {t : U u} {P Q : Partial l}

lemma compatible (e : K=Hull (triple t q a)) (w : t∈Base l)
    (j : D t=0) (p : D q=r*P q) (v : D a=r*P a) (m : x∈K) : D x=r*P x := by
  have rt (y : ℚ) : P (algebraMap ℚ (U u) y)=0 :=
    P.map_algebraMap ⟨_,(SigmaBracketBound.baseField l).algebraMap_mem y⟩
  let δ := SigmaJacobianPlane.raiseBase ℚ P rt
  rw [e] at m
  change D x=(r • δ) x
  apply deriv_eq_of_isAlgebraic_adjoin (mem_acl.mp m)
  rintro _ ⟨(i|(_|_)),rfl⟩
  · change D t=r*P t
    rw [j,small_zero _ w,mul_zero]
  · exact v
  exact p

lemma identify (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (w : ¬Full l K) (v : AlgebraicIndependent (Base l) (input q a))
    (k : axes P Q (input q a)) (p : t∈Ground l K) (e : K=Hull (triple t q a))
    (m : x∈K) (n : y∈K) : ham D E r x y=jac P Q r x y := by
  obtain ⟨d,g⟩ := stationary s h w v p
  obtain ⟨i,j,b,f⟩ := (show P q=1 ∧ P a=0 ∧ Q q=0 ∧ Q a=1 from k)
  have dp {x} (mx : x∈K) := compatible (P:=P) (r:=r) e p.2 d (by rw [h.dq,i,mul_one]) (by rw [h.da,j,mul_zero]) mx
  have ep {x} (mx : x∈K) := compatible (P:=Q) (r:=r) e p.2 g (by rw [h.eq,b,mul_zero]) (by rw [h.ea,f,mul_one]) mx
  rw [SigmaPoisson.eval,jac,dp m,ep n,ep m,dp n,div_eq_iff s.hr.nz]
  ring

#print axioms compatible
#print axioms identify
end
end SigmaConstantField

/-! A transcendental constant would force a closed finite-dimensional plane bracket, contradicting the two large nonunits. -/

namespace SigmaConstantField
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
open SigmaNoTranslation (input small_zero stationary)
open SigmaBracketBound (within jac obstruction original)
open SigmaGenericPair (pair)

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {t : U u} {P Q : Partial l}

theorem rigid (s : Space l K q a r b z c) (h : Frame l K q a r D E) (p : ¬Full l K)
    (g : Generic l 100 (input q a)) (nb : b≠0) (ib : b⁻¹∉regular l) : Rigid l K := by
  intro t m
  by_contra n
  have v := original g
  have e := field s v m n
  let S := {x | Point l K x}
  have mem (x) (a' : x∈S) : x∈Hull (triple t q a) := e.symm ▸ (show x∈K from a'.mem)
  have dim : FiniteDimensional (Base l) (Submodule.span (Base l) S) :=
    SigmaDenominators.span g S (Set.range (triple t q a)) (Set.finite_range _)
      (fun x a' => mem_acl.mp (mem x a')) (fun x a' => within (subset m) (mem x a'))
      (fun _ a' => a'.reg) (fun _ a' => (grade_one.mp a'.grade).2)
  obtain ⟨P,Q,j,hc⟩ := axes_exist v
  obtain ⟨x,hx,y,hy,out⟩ := obstruction hc S (fun _ a' => a'.reg) dim
    s.ql s.al s.rl s.bl s.hr.nz nb s.hr.nonunit ib s.e (j.norm _)
  apply out
  change Point l K (jac P Q r x y)
  rw [←identify s h p v j m e hx.mem hy.mem]
  exact SigmaPoisson.point s h p hx hy

#print axioms rigid
end
end SigmaConstantField
