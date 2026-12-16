import SigmaPullbackAll

/-! Transfer a derivative constructed with independent copies of one of the two inputs. -/

namespace SigmaDirections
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
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTwoPartials (slope phi_lift slope_lift unit_slope)

variable {u v : Ultrafilter ℕ} {N M q a r b z c : ℕ → ℕ} {C : ℕ → ℕ}
variable {l : Tendsto N u atTop} {f : ℕ → ℕ} {x : Fin 3 → U u}

def Direction (l : Tendsto N u atTop) (x : Fin 3 → U u) (q a r : U u) :=
  ∃ D : Derivation ℚ (U u) (U u), D q=0 ∧ D a=r ∧ Safe l (Hull x) D

theorem copy (l : Tendsto N u atTop) (p : ∀ᶠ i in u,N i≤ q i ∧ N i≤ a i)
    (s : Rich u N q a) (ai : AlgebraicIndependent ℚ x)
    (b : ∀ {v : Ultrafilter ℕ} {M f : ℕ → ℕ} (l' : Tendsto M v atTop)
      (h : Tendsto f v u), (∀ᶠ i in v,M i=N (f i)) →
      Branch l' (pull h (variableAt u q)) (pull h ∘ x)
        (pull h (variableAt u a)) (pull h (variableAt u r))) :
    Direction l x (variableAt u q) (variableAt u a) (variableAt u r) := by
  obtain ⟨d⟩ := SigmaCopies.copy l p s 5
  let m := l.comp d.anchor
  have e := b m d.anchor (.of_forall fun _ => rfl)
  have k (j) : ∀ᶠ i in d.v,N (d.f i)=N (d.g j i) := d.same.mono fun _ h => (h j).1.symm
  have w (j) : Branch m (pull d.anchor (variableAt u q)) (pull (d.proj j) ∘ x)
      (pull (d.proj j) (variableAt u a)) (pull (d.proj j) (variableAt u r)) := by
    rw [pull_at,←d.shared j]
    exact b m (d.proj j) (k j)
  have t : AlgebraicIndependent ℚ (fun j => pull (d.proj j) (variableAt u a)) := by
    simp only [pull_at]
    exact d.ind.comp Sum.inr Sum.inr_injective
  obtain ⟨j,D,g,o,h⟩ := branch e.sat e.base w t (by decide)
  obtain ⟨δ,n,hδ⟩ := SigmaPullback.descend l m (d.proj j) (k j) ai h
  have s := b m (d.proj j) (k j)
  refine ⟨δ,(pull (d.proj j)).injective ?_,(pull (d.proj j)).injective ?_,n⟩
  · rw [hδ _ ((reflects _).mp s.base),map_zero,d.shared]
    rwa [pull_at] at g
  rw [hδ _ ((reflects _).mp s.input)]
  exact o

#print axioms copy
end
end SigmaDirections

/-! A pair of successive transitions with the middle primes distinct. Both orientations give a valid slope. -/

namespace SigmaDirections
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
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTwoPartials (slope phi_lift slope_lift unit_slope)
open SigmaThreeMin (phi Step)

variable {u v : Ultrafilter ℕ} {N M q a r b z c : ℕ → ℕ} {C : ℕ → ℕ}
variable {l : Tendsto N u atTop} {f : ℕ → ℕ} {x : Fin 3 → U u}

structure Box (C N q a r b z c : ℕ) : Prop extends Two C N q a r b z c where
  ne : r≠b

def Run (u : Ultrafilter ℕ) (C : ℕ → ℕ) (N q a r b z c : ℕ → ℕ) :=
  ∀ᶠ i in u,Box (C (N i)) (N i) (q i) (a i) (r i) (b i) (z i) (c i)

variable (h : Run u C N q a r b z c)
include h

lemma Run.reduce (p : Tendsto f v u) (e : ∀ᶠ i in v,M i=N (f i)) :
    Run v C M (q ∘ f) (a ∘ f) (r ∘ f) (b ∘ f) (z ∘ f) (c ∘ f) := by
  filter_upwards [p.eventually h,e] with i hi he
  rw [he]
  exact hi

lemma Run.rowA : ∀ᶠ i in u,SigmaAddCoordinate.Row (C (N i)) (a i) (r i) (b i) ((phi ∘ q) i) := by
  filter_upwards [h] with i v
  exact ⟨v.e.src.ap.pos,v.e.dst.qp.pos,v.e.dst.ap.pos,Nat.succ_pos _,v.e.unit_b.2.symm,
    v.ha.trans (Nat.mul_le_mul_left _ v.e.dst.lq.le)⟩

lemma Run.rowQ (l : Tendsto N u atTop) (cp : SigmaEnvelope.Slow C) :
    ∀ᶠ i in u,SigmaAddCoordinate.Row (C (N i)) (q i) (r i) (b i) (slope (q i) (a i)) := by
  filter_upwards [h,l.eventually cp.triple] with i v hi
  exact ⟨v.e.src.qp.pos,v.e.dst.qp.pos,v.e.dst.ap.pos,by unfold SigmaTwoPartials.slope;positivity,
    unit_slope v.e hi v.ha,v.hq.trans (Nat.mul_le_mul_left _ v.e.dst.lq.le)⟩

lemma Run.sat (l : Tendsto N u atTop) (cp : SigmaEnvelope.Slow C) (p : AlgebraicIndependent ℚ (axes u q a r)) :
    Saturated l (axes u q a r) := by
  obtain ⟨d,k⟩ := coordinates p
  exact ⟨d,_,cover l cp (h.mono fun _ v => v.toTwo) k⟩

lemma Run.target : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i) ∧ r i≠b i ∧ r i≤ C (N i)*N i :=
  h.mono fun _ v => ⟨v.s,v.ne,v.hr⟩

#print axioms Run.reduce
#print axioms Run.rowA
#print axioms Run.rowQ
#print axioms Run.sat
#print axioms Run.target
end
end SigmaDirections

/-! The two choices of repeated prime both satisfy the one-coordinate extension theorem. -/

namespace SigmaDirections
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
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTwoPartials (slope phi_lift slope_lift unit_slope)
open SigmaThreeMin (phi Step)

variable {u v : Ultrafilter ℕ} {N M q a r b z c : ℕ → ℕ} {C : ℕ → ℕ}
variable {l : Tendsto N u atTop} {f : ℕ → ℕ} {x : Fin 3 → U u}
variable (h : Run u C N q a r b z c)
include h

theorem Run.branchA (l : Tendsto N u atTop) (cp : SigmaEnvelope.Slow C)
    (p : AlgebraicIndependent ℚ (axes u q a r)) :
    Branch l (variableAt u q) (axes u q a r) (variableAt u a) (variableAt u r) := by
  let y := axes u q a r
  refine ⟨h.sat l cp p,axis y 0,axis y 1,axis y 2,?_⟩
  intro w δ g m k
  obtain ⟨d,e,u'⟩ := g
  let W := extend w (variableAt u a)
  have n : variableAt u a∈Hull W := axis W (.inr ())
  have j : variableAt u q∈Hull W := inc m
  have t : Grade l (variableAt u a) 1 :=
    mobile l cp (h.mono fun _ s => ⟨s.e.src.la,s.ha⟩)
  have l' := SigmaBracketBound.step (h.mono fun _ s => s.e)
  have b' := SigmaTripleCharts.state j n l'
  have de : δ (variableAt u b*variableAt u r^2)=variableAt u (phi ∘ q) := by
    rw [eq_sub_of_add_eq l',phi_lift]
    simp only [map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
      smul_eq_mul,nsmul_eq_mul,k.own,k.zero m]
    ring
  obtain ⟨r',c'⟩ := SigmaAddCoordinate.arm u' cp h.rowA h.target t (transverse k) b' k de
  refine ⟨hull_le ?_,c'⟩
  intro i
  fin_cases i
  · exact j
  · exact n
  exact r'.1

theorem Run.branchQ (l : Tendsto N u atTop) (cp : SigmaEnvelope.Slow C)
    (p : AlgebraicIndependent ℚ (axes u q a r)) :
    Branch l (variableAt u a) (axes u q a r) (variableAt u q) (variableAt u r) := by
  let y := axes u q a r
  refine ⟨h.sat l cp p,axis y 1,axis y 0,axis y 2,?_⟩
  intro w δ g m k
  obtain ⟨d,e,u'⟩ := g
  let W := extend w (variableAt u q)
  have n : variableAt u q∈Hull W := axis W (.inr ())
  have j : variableAt u a∈Hull W := inc m
  have t : Grade l (variableAt u q) 1 :=
    mobile l cp (h.mono fun _ s => ⟨s.e.src.lq,s.hq⟩)
  have l' := SigmaBracketBound.step (h.mono fun _ s => s.e)
  have b' := SigmaTripleCharts.state n j l'
  have de : δ (variableAt u b*variableAt u r^2)=variableAt u (fun i => slope (q i) (a i)) := by
    rw [eq_sub_of_add_eq l',slope_lift]
    simp only [map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,Derivation.map_one_eq_zero,
      smul_eq_mul,nsmul_eq_mul,k.own,k.zero m]
    ring
  obtain ⟨r',c'⟩ := SigmaAddCoordinate.arm u' cp (h.rowQ l cp) h.target t (transverse k) b' k de
  refine ⟨hull_le ?_,c'⟩
  intro i
  fin_cases i
  · exact n
  · exact j
  exact r'.1

#print axioms Run.branchA
#print axioms Run.branchQ
end
end SigmaDirections

/-! Both normalized directions preserve the prime triple field and every height grade. -/

namespace SigmaDirections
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
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTwoPartials (slope phi_lift slope_lift unit_slope)
open SigmaThreeMin (phi Step)

variable {u v : Ultrafilter ℕ} {N M q a r b z c : ℕ → ℕ} {C : ℕ → ℕ}
variable {l : Tendsto N u atTop} {f : ℕ → ℕ} {x : Fin 3 → U u}

lemma axes_pull (p : Tendsto f v u) (q a r : ℕ → ℕ) :
    pull p ∘ axes u q a r=axes v (q ∘ f) (a ∘ f) (r ∘ f) := by
  funext i
  fin_cases i <;> simp [axes,pull_at]

lemma axes_ind (p : Tendsto f v u) (i : AlgebraicIndependent ℚ (axes u q a r)) :
    AlgebraicIndependent ℚ (axes v (q ∘ f) (a ∘ f) (r ∘ f)) := by
  rw [←axes_pull p]
  exact i.map' (f:=(pull p).toRatAlgHom) (pull p).injective

theorem directions (l : Tendsto N u atTop) (cp : SigmaEnvelope.Slow C)
    (h : Run u C N q a r b z c) (i : AlgebraicIndependent ℚ (axes u q a r))
    (s : Rich u N q a) (t : Rich u N a q) :
    Direction l (axes u q a r) (variableAt u a) (variableAt u q) (variableAt u r) ∧
    Direction l (axes u q a r) (variableAt u q) (variableAt u a) (variableAt u r) := by
  constructor
  · apply copy l (h.mono fun _ g => ⟨g.e.src.la.le,g.e.src.lq.le⟩) t i
    intro v M f l' p e
    rw [pull_at,axes_pull,pull_at,pull_at]
    exact (h.reduce p e).branchQ l' cp (axes_ind p i)
  apply copy l (h.mono fun _ g => ⟨g.e.src.lq.le,g.e.src.la.le⟩) s i
  intro v M f l' p e
  rw [pull_at,axes_pull,pull_at,pull_at]
  exact (h.reduce p e).branchA l' cp (axes_ind p i)

#print axioms axes_pull
#print axioms axes_ind
#print axioms directions
end
end SigmaDirections
