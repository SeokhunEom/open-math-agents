import SigmaFourthAxisAll

/-! Every further bounded prime decomposition of a three-coordinate state is algebraic over that triple. -/

namespace SigmaFourRelation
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
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)
open SigmaRelativeBudget hiding factor
open SigmaTripleCharts
open SigmaFourthAxis MvPolynomial

variable {u : Ultrafilter ℕ} {m q a r b z c v f : ℕ → ℕ} {C : ℕ}
variable {l : Tendsto m u atTop}

structure Three (C m q a r b z c v f : ℕ) : Prop extends Two C m q a r b z c where
  t : Step m z c v f
  ne : z≠c
  hz : z≤ C*m

lemma advance {B : ℕ → ℕ} (l : Tendsto m u atTop) (cp : SigmaEnvelope.Slow B)
    (p : ∀ᶠ i in u,Three (B (m i)) (m i) (q i) (a i) (r i) (b i) (z i) (c i) (v i) (f i))
    (ai : AlgebraicIndependent ℚ (axes u q a r)) :
    variableAt u z∈Hull (axes u q a r) ∧ variableAt u c∈Hull (axes u q a r) := by
  obtain ⟨d,k⟩ := coordinates ai
  have E := SigmaBracketBound.step (p.mono fun _ h => h.e)
  have S := SigmaBracketBound.step (p.mono fun _ h => h.s)
  have nq : variableAt u q∈Hull (axes u q a r) := axis (axes u q a r) 0
  have na : variableAt u a∈Hull (axes u q a r) := axis (axes u q a r) 1
  have nr : variableAt u r∈Hull (axes u q a r) := axis (axes u q a r) 2
  have nb := cofactor nq na nr (show variableAt u r≠0 from ai.ne_zero 2) E
  exact propagate (cover l cp (p.mono fun _ h => h.toTwo) k) cp (r:=v) (b:=f)
    (p.mono fun _ h => ⟨h.t,h.ne,h.hz⟩) (state nr nb S)

lemma next (l : Tendsto m u atTop) (cp : 0< C)
    (p : ∀ᶠ i in u,Three C (m i) (q i) (a i) (r i) (b i) (z i) (c i) (v i) (f i))
    (ai : AlgebraicIndependent ℚ (axes u q a r)) :
    variableAt u z∈Hull (axes u q a r) ∧ variableAt u c∈Hull (axes u q a r) := by
  exact advance l (SigmaEnvelope.constant cp) p ai

#print axioms advance

theorem dependent (l : Tendsto m u atTop) (cp : 0< C)
    (p : ∀ᶠ i in u,Three C (m i) (q i) (a i) (r i) (b i) (z i) (c i) (v i) (f i)) :
    ¬AlgebraicIndependent ℚ (extend (axes u q a r) (variableAt u z)) := by
  intro h
  obtain ⟨j,y⟩ := ai_sum_iff.mp h
  exact (algebraicIndependent_unique_type_iff.mp y)
    (mem_acl.mp (next l cp p j).1)

#print axioms next
#print axioms dependent
end
end SigmaFourRelation

/-! Enumerate all rational polynomials and use finite products to make a single relation work on every sufficiently large window. -/

namespace SigmaFourRelation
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
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)
open SigmaRelativeBudget hiding factor
open SigmaTripleCharts
open SigmaFourthAxis MvPolynomial

variable {u : Ultrafilter ℕ} {m q a r b z c v f : ℕ → ℕ} {C : ℕ}
variable {l : Tendsto m u atTop}

abbrev Poly := MvPolynomial (Fin 3 ⊕ Unit) ℚ
abbrev tuple (q a r z : ℕ) := extend ![(q:ℚ),(a:ℚ),(r:ℚ)] (z:ℚ)

lemma limit (l : Tendsto m u atTop) (cp : 0< C)
    (p : ∀ᶠ i in u,Three C (m i) (q i) (a i) (r i) (b i) (z i) (c i) (v i) (f i)) :
    ∃ P : Poly,P≠0 ∧ ∀ᶠ i in u,eval (tuple (q i) (a i) (r i) (z i)) P=0 := by
  let w := fun i => tuple (q i) (a i) (r i) (z i)
  have e : (fun j => liftQ u (fun i => w i j))=extend (axes u q a r) (variableAt u z) := by
    funext j
    rcases j with j|j
    · fin_cases j <;> rfl
    rfl
  have h := dependent l cp p
  rw [←e,algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨P,h,n⟩ := h
  exact ⟨P,n,mk_eq_zero.mp ((SigmaLookup.eval_transfer u w P).symm.trans h)⟩

theorem uniform (cp : 0< C) :
    ∃ P : Poly,P≠0 ∧ ∃ L : ℕ, ∀ m> L, ∀ q a r b z c v f, Three C m q a r b z c v f →
      eval (tuple q a r z) P=0 := by
  obtain ⟨g,hg⟩ := exists_surjective_nat Poly
  let good (i : ℕ) := (Finset.range (i+1)).filter (fun j => g j≠0)
  let p (i : ℕ) := ∏ j ∈ good i, g j
  have np (i : ℕ) : p i≠0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hj => (Finset.mem_filter.mp hj).2
  by_contra! fail
  choose m big q a r b z c v f e missed using fun i : ℕ => fail (p i) (np i) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto m u atTop := tendsto_atTop_mono (fun i => (big i).le) tl
  obtain ⟨P,nP,eq⟩ := limit tm cp (.of_forall e)
  obtain ⟨j,rfl⟩ := hg P
  obtain ⟨i,w,l⟩ := (eq.and (tl.eventually (eventually_ge_atTop j))).exists
  have goodj : j∈good i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),nP⟩
  apply missed i
  unfold p
  rw [map_prod]
  exact Finset.prod_eq_zero goodj w

#print axioms limit
#print axioms uniform
end
end SigmaFourRelation

/-! Every prime chain satisfies the relation at every eligible position, with no density assumption. -/

namespace SigmaFourRelation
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
open ArithmeticJacobian hiding logdet
open SigmaGenericPair (variableAt)
open SigmaThreeMin (phi Step disjoint)
open SigmaRelativeBudget hiding factor
open SigmaTripleCharts
open SigmaFourthAxis MvPolynomial

variable {u : Ultrafilter ℕ} {m q a r b z c v f : ℕ → ℕ} {C : ℕ}
variable {l : Tendsto m u atTop}

open SigmaSieve (Chain)

theorem chain (cp : 0< C) :
    ∃ P : Poly,P≠0 ∧ ∃ L : ℕ, ∀ m> L, ∀ n a q, Chain m n a q →
      ∀ i,i+2< n → q i≤ C*m → a i≤ C*m → q (i+1)≤ C*m → q (i+2)≤ C*m →
        eval (tuple (q i) (a i) (q (i+1)) (q (i+2))) P=0 := by
  obtain ⟨P,np,L,w⟩ := uniform cp
  refine ⟨P,np,L,?_⟩
  intro m h n a q e i k pq pa pr pz
  obtain ⟨_,_,ne,_,modz,_⟩ := e.1 (i+2) k.le
  exact w m h _ _ _ (a (i+1)) _ (a (i+2)) (q (i+3)) (a (i+3))
    ⟨⟨e.edge (by omega : i< n),e.edge (by omega : i+1< n),modz,pq,pa,pr⟩,e.edge k,ne.symm,pz⟩

#print axioms chain
end
end SigmaFourRelation
