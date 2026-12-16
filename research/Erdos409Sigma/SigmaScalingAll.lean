import SigmaConstantFieldAll

/-! On a common triple field, flatness compares the two consecutive brackets. -/

namespace SigmaScaling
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

lemma change_frame (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (t : Space l K r b z c v f) (k : Frame l K r b z G H) (p : ¬Full l K)
    (m : x∈K) : ham D E r r b*H x=z*ham D E r r x ∧
    ham D E r r b*G x=z*(-ham D E r b x) := by
  have i := flat t k p h.left m
  have j := flat t k p h.right m
  rw [SigmaPoisson.eval,SigmaPoisson.eval,SigmaPoisson.eval]
  have nr := s.hr.nz
  constructor
  · field_simp
    linear_combination E r*i-D r*j
  field_simp
  linear_combination D b*j-E b*i

lemma divide (g : LargePrime l z) (m : z∈K) (n : Point l K x) (e : SigmaPrimeResidue.Div l z x) :
    ∃ t∈Ground l K,x=z*t := by
  obtain ⟨t,ht,e⟩ := e
  refine ⟨t,⟨?_,grade_zero.mp (g.lower t 0 (e ▸ n.grade) ht)⟩,e⟩
  have w : t=x/z := by rw [e,mul_div_cancel_left₀ _ g.nz]
  rw [w]
  exact K.div_mem n.mem m

#print axioms change_frame
#print axioms divide
end
end SigmaScaling

/-! The second frame cannot send both old coordinates to constant multiples of the new normalizing prime. -/

namespace SigmaScaling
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

lemma no_scale (s : Space l K q a r b z c) (h : Frame l K r b z G H)
    (w : Rigid l K) (i : x∈Ground l K) (j : y∈Ground l K)
    (m : H q=z*x) (n : H a=z*y) : False := by
  have d := motion H s.e
  rw [h.eq,h.ea,m,n] at d
  have e : SigmaFirstFrame.slope q a*x+phi q*y=r^2 := by
    apply mul_left_cancel₀ s.hz.nz
    linear_combination d
  obtain ⟨δ,k⟩ := s.cover
  have dq : δ 2 q=0 := by simpa using k.1.dual 2 0
  have da : δ 2 a=0 := by simpa using k.1.dual 2 1
  have dr : δ 2 r=1 := by simpa using k.1.dual 2 2
  have two : δ 2 2=0 := SigmaNoTranslation.two _
  have p := congrArg (δ 2) e
  simp [SigmaFirstFrame.slope,phi,Derivation.leibniz,Derivation.leibniz_pow,dq,da,dr,w.kill _ i,w.kill _ j,
    two,s.hr.nz] at p

lemma divides (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (t : Space l K r b z c v f) (k : Frame l K r b z G H) (p : ¬Full l K)
    (w : Rigid l K) : SigmaPrimeResidue.Div l z (ham D E r r b) := by
  rcases s.hz.cases _ (point s h p s.rl s.bl).reg with e|e
  · exact e
  have mult {x} (m : Point l K x) : ∃ u∈Ground l K,H x=z*u :=
    divide s.hz s.zl.mem (m.act k.right) (e.cancel (m.act k.right).reg
      (point s h p s.rl m).reg (change_frame s h t k p m.mem).1)
  obtain ⟨x,i,m⟩ := mult s.ql
  obtain ⟨y,j,n⟩ := mult s.al
  exact (no_scale s k w i j m n).elim

#print axioms no_scale
#print axioms divides
end
end SigmaScaling

/-! Consecutive brackets agree on the next pair up to a constant. The four corresponding operators preserve every grade. -/

namespace SigmaScaling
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

lemma transfer (s : Safe l K D) (h : ∀ x∈K,E x=D x) : Safe l K E := by
  constructor
  · intro x m
    rw [h x m]
    exact s.stable _ m
  intro x m j p
  rw [h x m]
  exact s.grade _ m _ p

lemma proportional (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (t : Space l K r b z c v f) (k : Frame l K r b z G H) (p : ¬Full l K)
    (w : Rigid l K) : ∃ u∈Ground l K,ham D E r r b=z*u ∧
    ∀ x∈K,ham D E r r x=u*H x ∧ ham D E r b x= -u*G x := by
  obtain ⟨u,m,e⟩ := divide s.hz s.zl.mem (point s h p s.rl s.bl) (divides s h t k p w)
  refine ⟨u,m,e,?_⟩
  intro x a'
  obtain ⟨i,j⟩ := change_frame s h t k p a'
  rw [e] at i j
  constructor
  · apply mul_left_cancel₀ s.hz.nz
    linear_combination -i
  apply mul_left_cancel₀ s.hz.nz
  linear_combination j

theorem preserves (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (t : Space l K r b z c v f) (k : Frame l K r b z G H) (p : ¬Full l K)
    (w : Rigid l K) : Safe l K (ham D E r q) ∧ Safe l K (ham D E r a) ∧
    Safe l K (ham D E r r) ∧ Safe l K (ham D E r b) := by
  obtain ⟨u,m,_,e⟩ := proportional s h t k p w
  have n : -u∈Ground l K := neg_mem m
  refine ⟨transfer h.right (fun _ _ => SigmaPoisson.at_q s h),
    transfer (safe_mul h.left (neg_mem (one_mem K)) (neg_mem (one_mem (Base l)))) ?_,
    transfer (safe_mul k.right m.1 m.2) (fun x a' => (e x a').1),
    transfer (safe_mul k.left n.1 n.2) (fun x a' => (e x a').2)⟩
  intro x _
  change ham D E r a x= -1*D x
  rw [SigmaPoisson.at_a s h,neg_one_mul]

#print axioms transfer
#print axioms proportional
#print axioms preserves
end
end SigmaScaling
