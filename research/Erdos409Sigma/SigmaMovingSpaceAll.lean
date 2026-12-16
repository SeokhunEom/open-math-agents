import SigmaResidualSlopesAll

/-! Associate a three-generator subspace to a prime and its derivatives. -/

namespace SigmaMovingSpace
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
open SigmaSmallField SigmaResidualSlopes

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {p : U u}

def V (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u)) (r : U u)
    (D E : Derivation ℚ (U u) (U u)) :=
  Submodule.span (Ground l K) (Set.range ![r,D r,E r])

lemma given (m : x∈V l K r D E) : Expression l K r D E x := by
  obtain ⟨d,e⟩ := (Submodule.mem_span_range_iff_exists_fun (Ground l K)).mp m
  rw [Fin.sum_univ_three] at e
  exact ⟨_,_,_,(d 0).property,(d 1).property,(d 2).property,e.symm⟩

lemma gen : r∈V l K r D E ∧ D r∈V l K r D E ∧ E r∈V l K r D E := by
  have p (i : Fin 3) : (![r,D r,E r] i)∈V l K r D E :=
    Submodule.subset_span (Set.mem_range_self i)
  exact ⟨p 0,p 1,p 2⟩

lemma scalar {T : Submodule (Ground l K) (U u)} (m : x∈Ground l K) (p : y∈T) : x*y∈T :=
  T.smul_mem ⟨x,m⟩ p

lemma rank (s : Restricted l K p q r D E) : finrank (Ground l K) (V l K r D E)=3 := by
  have a : LinearIndependent (Ground l K) ![r,D r,E r] := by
    rw [Fintype.linearIndependent_iff]
    intro g e i
    rw [Fin.sum_univ_three] at e
    obtain ⟨x,y,z⟩ := s.free _ _ _ (g 0).property (g 1).property (g 2).property e
    fin_cases i
    · exact Subtype.ext x
    · exact Subtype.ext y
    exact Subtype.ext z
  rw [V,finrank_span_eq_card a,Fintype.card_fin]

lemma inside (t : Point l K r) (d : Safe l K D) (e : Safe l K E) (m : x∈V l K r D E) :
    x∈K := by
  obtain ⟨i,j,k,a,b,c,w⟩ := given m
  rw [w]
  exact add_mem (add_mem (mul_mem a.1 t.mem) (mul_mem b.1 (t.act d).mem))
    (mul_mem c.1 (t.act e).mem)

#print axioms given
#print axioms gen
#print axioms scalar
#print axioms rank
#print axioms inside
end
end SigmaMovingSpace

/-! Under full rank the commutator must supply a third basis vector. Its value on the scale prime is a nonzero small multiple of the following one. -/

namespace SigmaMovingSpace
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
open SigmaSmallField SigmaResidualSlopes

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {p : U u}

lemma ground (s : Safe l K G) (m : x∈Ground l K) : G x∈Ground l K :=
  ⟨s.stable _ m.1,small_derivative s m.1 m.2⟩

lemma close {T : Submodule (Ground l K) (U u)} (s : Safe l K G)
    (a : x∈Ground l K) (t : y∈T) (d : G y∈T) : G (x*y)∈T := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
  exact add_mem (scalar a d) (scalar (ground s a) t)

lemma closure (s : Safe l K G) (a : G r∈V l K r D E) (b : G (D r)∈V l K r D E)
    (c : G (E r)∈V l K r D E) (m : x∈V l K r D E) : G x∈V l K r D E := by
  obtain ⟨i,j,k,u,v,w,e⟩ := given m
  rw [e,map_add,map_add]
  exact add_mem (add_mem (close s u gen.1 a) (close s v gen.2.1 b)) (close s w gen.2.2 c)

lemma contact (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (b' : Restricted l K p q r D E) (t : Full l K) : det3 D E ⁅D,E⁆ q a r≠0 := by
  intro n
  obtain ⟨i,j,g,w,u⟩ := short s h t n (safe_lie h.left h.right)
  have e := u q s.ql.mem
  rw [comm_q h,h.dq,h.eq] at e
  have k := b'.free i 0 1 g (zero_mem _) (one_mem _) (by linear_combination -e)
  exact one_ne_zero k.2.2

lemma next (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (n : det3 D E ⁅D,E⁆ q a r≠0) : ∃ t∈Ground l K,t≠0 ∧ ⁅D,E⁆ r=z*t := by
  refine ⟨_,normalized s h.left h.right (safe_lie h.left h.right),
    div_ne_zero n (mul_ne_zero (pow_ne_zero _ s.hr.nz) s.hz.nz),?_⟩
  have w := recover s D E ⁅D,E⁆
  rw [comm_value h,mul_assoc] at w
  exact mul_left_cancel₀ (pow_ne_zero 2 s.hr.nz) w

#print axioms ground
#print axioms close
#print axioms closure
#print axioms contact
#print axioms next
end
end SigmaMovingSpace

/-! Apply the two nested brackets to the original pair. Their mixed terms give three times the derivative of the prime under the commutator. -/

namespace SigmaMovingSpace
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
open SigmaSmallField SigmaResidualSlopes

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {p : U u}

lemma first (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (n : det3 D E ⁅D,E⁆ q a r≠0) (g : Safe l K G) : G q∈V l K r D E ∧ G a∈V l K r D E := by
  obtain ⟨i,j,k,u,v,w,m⟩ := SigmaFirstFrame.basis s h.left h.right (safe_lie h.left h.right) n g
  constructor
  · rw [m _ s.ql.mem,h.dq,h.eq,comm_q h,mul_zero,add_zero]
    exact add_mem (scalar u gen.1) (scalar w (neg_mem gen.2.2))
  rw [m _ s.al.mem,h.da,h.ea,comm_a h,mul_zero,zero_add]
  exact add_mem (scalar v gen.1) (scalar w gen.2.1)

lemma stable (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (n : det3 D E ⁅D,E⁆ q a r≠0) (m : x∈V l K r D E) :
    D x∈V l K r D E ∧ E x∈V l K r D E := by
  let W := ⁅D,E⁆
  have w := safe_lie h.left h.right
  obtain ⟨d,e⟩ := first s h n (safe_lie h.left w)
  obtain ⟨f,g⟩ := first s h n (safe_lie h.right w)
  rw [Derivation.commutator_apply,comm_q h,h.dq,map_neg] at d
  rw [Derivation.commutator_apply,comm_a h,h.da,map_zero,sub_zero] at e
  rw [Derivation.commutator_apply,comm_q h,h.eq,map_neg,map_zero,sub_zero] at f
  rw [Derivation.commutator_apply,comm_a h,h.ea] at g
  have j : (3:U u)∈Ground l K := by norm_num
  have o : W r∈V l K r D E := by
    have t := scalar ((Ground l K).inv_mem j) (neg_mem (add_mem d g))
    have k : (3:U u)⁻¹ * -(-D (E r)-W r+(E (D r)-W r))=W r := by
      unfold W
      rw [Derivation.commutator_apply]
      ring
    rwa [←k]
  constructor
  · apply closure h.left gen.2.1 e _ m
    simpa only [W,sub_add_cancel,neg_neg] using neg_mem (add_mem d o)
  apply closure h.right gen.2.2 _ _ m
  · simpa only [W,sub_add_cancel] using add_mem g o
  simpa using neg_mem f

#print axioms first
#print axioms stable
end
end SigmaMovingSpace

/-! The next prime and its first derivatives lie in the same three-dimensional space, so the space is unchanged by a shift. -/

namespace SigmaMovingSpace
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
open SigmaSmallField SigmaResidualSlopes

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {p : U u}

lemma comm (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (n : det3 D E ⁅D,E⁆ q a r≠0) (m : x∈V l K r D E) :
    ⁅D,E⁆ x∈V l K r D E := by
  rw [Derivation.commutator_apply]
  obtain ⟨d,e⟩ := stable s h n m
  exact sub_mem (stable s h n e).1 (stable s h n d).2

lemma invariant (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (n : det3 D E ⁅D,E⁆ q a r≠0) (g : Safe l K G) (m : x∈V l K r D E) :
    G x∈V l K r D E := by
  obtain ⟨i,j,k,u,v,w,e⟩ := SigmaFirstFrame.basis s h.left h.right (safe_lie h.left h.right) n g
  rw [e _ (inside s.rl h.left h.right m)]
  obtain ⟨a,b⟩ := stable s h n m
  exact add_mem (add_mem (scalar u a) (scalar v b)) (scalar w (comm s h n m))

theorem shift (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (g : Frame l K r b z G H) (b' : Restricted l K p q r D E)
    (e : Restricted l K q r z G H) (t : Full l K) : V l K z G H=V l K r D E := by
  have n := contact s h b' t
  obtain ⟨i,m,o,w⟩ := next s h n
  have z' : z∈V l K r D E := by
    have k := scalar ((Ground l K).inv_mem m) (comm s h n gen.1)
    rwa [w,mul_comm z,inv_mul_cancel_left₀ o] at k
  have : FiniteDimensional (Ground l K) (V l K r D E) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_eq _ ((rank e).trans (rank b').symm)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  fin_cases j
  · exact z'
  · exact invariant s h n g.left z'
  exact invariant s h n g.right z'

#print axioms comm
#print axioms invariant
#print axioms shift
end
end SigmaMovingSpace

/-! Four successive windows exclude a third independent direction. -/

namespace SigmaMovingSpace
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
open SigmaSmallField SigmaResidualSlopes

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {p : U u}

theorem collapse {o : U u} {A B J L : Derivation ℚ (U u) (U u)}
    (m : Slim l K)
    (s₀ : Space l K p o q a r b) (s₁ : Space l K q a r b z c)
    (s₂ : Space l K r b z c v f) (s₃ : Space l K z c v f x y)
    (h₀ : Frame l K p o q A B) (h₁ : Frame l K q a r D E)
    (h₂ : Frame l K r b z G H) (h₃ : Frame l K z c v J L) : ¬Full l K := by
  intro t
  have a₁ := obstruction s₀ s₁ h₀ h₁ t m
  have a₂ := obstruction s₁ s₂ h₁ h₂ t m
  have a₃ := obstruction s₂ s₃ h₂ h₃ t m
  have e := shift s₁ h₁ h₂ a₁ a₂ t
  have g := shift s₂ h₂ h₃ a₂ a₃ t
  apply a₃.miss
  · apply given
    rw [g,e]
    exact gen.1
  apply given
  rw [g]
  exact gen.1

#print axioms collapse
end
end SigmaMovingSpace
