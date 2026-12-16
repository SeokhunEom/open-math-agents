import SigmaNoFramesAll

/-! Data from three consecutive transitions in a bounded prime chain. -/

namespace SigmaFrameSample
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
open SigmaGenericPair (generic pair)
open SigmaThreeMin (disjoint)
open SigmaTwoPartials (phi_lift)
open SigmaTripleCharts (axes cover three cofactor)
open SigmaFourRelation (Three)
open SigmaDense (Sample)
open SigmaBracketBound (Window)
open SigmaNoTranslation (input)

variable {u : Ultrafilter ℕ} {N q a r b z c v f : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ → ℕ}

structure Visit (C m q a r b z c v f : ℕ) : Prop where
  t : Three C m q a r b z c v f
  w : Window C m q a r b
  ne : r≠b
  hc : c≤ C*m

structure Row (u : Ultrafilter ℕ) (C : ℕ → ℕ) (N q a r b z c v f : ℕ → ℕ) : Prop where
  visits : ∀ᶠ i in u,Visit (C (N i)) (N i) (q i) (a i) (r i) (b i) (z i) (c i) (v i) (f i)
  sample : Sample u N q a

variable (e : Row u C N q a r b z c v f)
include e

lemma Row.ind (l : Tendsto N u atTop) (p : SigmaEnvelope.Slow C) :
    AlgebraicIndependent ℚ (axes u q a r) :=
  three (SigmaJacobianClosure.flexible l p e.sample (e.visits.mono fun _ g => g.w))

lemma Row.generic (l : Tendsto N u atTop) (p : SigmaEnvelope.Slow C) :
    Generic l 100 (input (variableAt u q) (variableAt u a)) := by
  change Generic l 100 (pair u q a)
  apply SigmaGenericPair.generic l e.sample.diffuse
  filter_upwards [e.visits,l.eventually p.cube] with i j g
  have m := j.t.e.src.scale
  exact ⟨SigmaBracketBound.cubic_bound m g j.w.upper.1,SigmaBracketBound.cubic_bound m g j.w.upper.2.1,
    r i,b i,z i,c i,j.t.e,j.t.s,j.w.away⟩

#print axioms Row.ind
#print axioms Row.generic
end
end SigmaFrameSample

/-! Build the triple field together with its graded volume, invertibility data, and consecutive coordinates. -/

namespace SigmaFrameSample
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
open SigmaGenericPair (generic pair)
open SigmaThreeMin (disjoint)
open SigmaTwoPartials (phi_lift)
open SigmaTripleCharts (axes cover three cofactor)
open SigmaFourRelation (Three)
open SigmaDense (Sample)
open SigmaBracketBound (Window)
open SigmaNoTranslation (input)

variable {u : Ultrafilter ℕ} {N q a r b z c v f : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ → ℕ}
variable (e : Row u C N q a r b z c v f)
include e

lemma Row.space (l : Tendsto N u atTop) (p : SigmaEnvelope.Slow C) :
    Space l (Hull (axes u q a r)) (variableAt u q) (variableAt u a) (variableAt u r)
      (variableAt u b) (variableAt u z) (variableAt u c) := by
  have i := e.ind l p
  have h := e.visits.mono fun _ j => j.t
  obtain ⟨d,k⟩ := coordinates i
  obtain ⟨mz,mc⟩ := SigmaFourRelation.advance l p h i
  have e₁ := SigmaBracketBound.step (h.mono fun _ j => j.e)
  have e₂ := SigmaBracketBound.step (h.mono fun _ j => j.s)
  have hr := prime l (h.mono fun _ j => j.e.dst.lq.le) (h.mono fun _ j => j.e.dst.qp)
  have hz := prime l (h.mono fun _ j => j.s.dst.lq.le) (h.mono fun _ j => j.s.dst.qp)
  have mq : variableAt u q∈Hull (axes u q a r) := axis (axes u q a r) 0
  have ma : variableAt u a∈Hull (axes u q a r) := axis (axes u q a r) 1
  have mr : variableAt u r∈Hull (axes u q a r) := axis (axes u q a r) 2
  have mb := cofactor mq ma mr hr.nz e₁
  refine ⟨⟨mq,SigmaTripleCharts.mobile l p (h.mono fun _ j => ⟨j.e.src.lq,j.hq⟩)⟩,
    ⟨ma,SigmaTripleCharts.mobile l p (h.mono fun _ j => ⟨j.e.src.la,j.ha⟩)⟩,
    ⟨mr,SigmaTripleCharts.mobile l p (h.mono fun _ j => ⟨j.e.dst.lq,j.hr⟩)⟩,
    ⟨mb,SigmaTripleCharts.mobile l p (e.visits.mono fun _ j => ⟨j.t.e.dst.la,j.w.upper.2.2.2⟩)⟩,
    ⟨mz,SigmaTripleCharts.mobile l p (h.mono fun _ j => ⟨j.s.dst.lq,j.hz⟩)⟩,
    ⟨mc,SigmaTripleCharts.mobile l p (e.visits.mono fun _ j => ⟨j.t.s.dst.la,j.hc⟩)⟩,
    hr,hz,?_,?_,?_,e₁,e₂,rfl,⟨d,cover l p (h.mono fun _ j => j.toTwo) k⟩⟩
  · rw [←phi_lift]
    exact coprime l (h.mono fun _ j => j.e.unit_b.2.symm)
  · rw [←phi_lift]
    exact coprime l (h.mono fun i j => disjoint j.s.dst.qp j.w (q i))
  rw [←phi_lift]
  exact coprime l (h.mono fun _ j => j.s.unit_b.2.symm)

#print axioms Row.space
end
end SigmaFrameSample

/-! Both directions are defined on this field. Overlapping triples of full algebraic dimension give equal fields. -/

namespace SigmaFrameSample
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
open SigmaGenericPair (generic pair)
open SigmaThreeMin (disjoint)
open SigmaTwoPartials (phi_lift)
open SigmaTripleCharts (axes cover three cofactor)
open SigmaFourRelation (Three)
open SigmaDense (Sample)
open SigmaBracketBound (Window)
open SigmaNoTranslation (input)

variable {u : Ultrafilter ℕ} {N q a r b z c v f : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ → ℕ}
variable (e : Row u C N q a r b z c v f)
include e

lemma Row.frame (l : Tendsto N u atTop) (p : SigmaEnvelope.Slow C) :
    ∃ D E, Frame l (Hull (axes u q a r)) (variableAt u q) (variableAt u a) (variableAt u r) D E := by
  have w : SigmaDirections.Run u C N q a r b z c :=
    e.visits.mono fun _ j => ⟨j.t.toTwo,j.ne⟩
  obtain ⟨⟨D,j,k,s⟩,E,m,n,t⟩ := SigmaDirections.directions l p w (e.ind l p)
    e.sample.first e.sample.second
  exact ⟨D,E,s,t,k,j,m,n⟩

lemma Row.eq_next (l : Tendsto N u atTop) (p : SigmaEnvelope.Slow C)
    (i : AlgebraicIndependent ℚ (axes u r b z)) : Hull (axes u r b z)=Hull (axes u q a r) := by
  have s := e.space l p
  have h : Hull (axes u r b z)≤ Hull (axes u q a r) := by
    apply hull_le
    intro j
    fin_cases j
    · exact s.rl.mem
    · exact s.bl.mem
    exact s.zl.mem
  apply le_antisymm h
  intro x m
  by_contra n
  have k := grows i n
  have g := dimension k (y:=axes u q a r) (by
    rintro (j|j)
    · exact h (axis _ j)
    exact m)
  simp at g

#print axioms Row.frame
#print axioms Row.eq_next
end
end SigmaFrameSample

/-! The four local constructions glue over one field. The second input is generic and b is a large nonunit. -/

namespace SigmaFrameSample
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
open SigmaGenericPair (generic pair)
open SigmaThreeMin (disjoint)
open SigmaTwoPartials (phi_lift)
open SigmaTripleCharts (axes cover three cofactor)
open SigmaFourRelation (Three)
open SigmaDense (Sample)
open SigmaBracketBound (Window)
open SigmaNoTranslation (input)

variable {u : Ultrafilter ℕ} {N q a r b z c v f : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ → ℕ}

theorem impossible {p o x y i j : ℕ → ℕ} (l : Tendsto N u atTop) (cp : SigmaEnvelope.Slow C)
    (e₀ : Row u C N p o q a r b z c) (e₁ : Row u C N q a r b z c v f)
    (e₂ : Row u C N r b z c v f x y) (e₃ : Row u C N z c v f x y i j) : False := by
  have s₀ := e₀.space l cp
  have s₁ := e₁.space l cp
  have s₂ := e₂.space l cp
  have s₃ := e₃.space l cp
  obtain ⟨_,_,h₀⟩ := e₀.frame l cp
  obtain ⟨_,_,h₁⟩ := e₁.frame l cp
  obtain ⟨_,_,h₂⟩ := e₂.frame l cp
  obtain ⟨_,_,h₃⟩ := e₃.frame l cp
  rw [e₂.eq_next l cp (e₃.ind l cp)] at s₃ h₃
  rw [e₁.eq_next l cp (e₂.ind l cp)] at s₃ h₃ s₂ h₂
  rw [e₀.eq_next l cp (e₁.ind l cp)] at s₃ h₃ s₂ h₂ s₁ h₁
  have n := SigmaDenominators.large (x:=b) l (e₁.visits.mono fun _ e => e.t.e.dst.la.le)
  exact SigmaNoFrames.exclude s₀ s₁ s₂ s₃ h₀ h₁ h₂ h₃ (e₁.generic l cp) n.1 n.2

#print axioms impossible
end
end SigmaFrameSample
