import SigmaPrimeFaceAll

/-! Move an integer polynomial congruence into the regular ring and reduce it to the residue field. -/

namespace SigmaResidueCount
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
open SigmaPrimeResidue MvPolynomial
open SigmaGenericPair (variableAt)
open SigmaTripleCharts (axes three)
open SigmaFourRelation (Three)
open SigmaTripleDensity (bounded Limit Mark uniform)
open SigmaSieve (Chain)
open SigmaDense (pull level Sample Unique support unique_chain)

variable {u : Ultrafilter ℕ} {N q a r b z c v f : ℕ → ℕ} {C m n i : ℕ}
variable {P : MvPolynomial (Fin 2) ℤ}

def value (P : MvPolynomial (Fin 2) ℤ) (q r : ℕ) : ℤ := eval ![(q:ℤ),(r:ℤ)] P

def overQ (P : MvPolynomial (Fin 2) ℤ) := MvPolynomial.map (Int.castRingHom ℚ) P

lemma inject (h : P≠0) : overQ P≠0 := by
  intro w
  exact h (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    (w.trans (map_zero _).symm))

lemma cast (P : MvPolynomial (Fin 2) ℤ) (q r : ℕ) :
    eval ![(q:ℚ),(r:ℚ)] (overQ P)=(value P q r:ℚ) := by
  change _=Int.castRingHom ℚ (eval ![(q:ℤ),(r:ℤ)] P)
  rw [overQ,eval_map,←eval₂_id,hom_eval₂]
  have e : (Int.castRingHom ℚ) ∘ ![(q:ℤ),(r:ℤ)]=![(q:ℚ),(r:ℚ)] := by
    funext i
    fin_cases i <;> simp
  rw [←e]
  rfl

lemma divides {l : Tendsto N u atTop} (h : ∀ᶠ i in u,(z i:ℤ)∣value P (q i) (r i)) :
    SigmaPrimeResidue.Div l (variableAt u z)
      (aeval ![variableAt u q,variableAt u r] (overQ P)) := by
  let w := fun i => ![(q i:ℚ),(r i:ℚ)]
  have v := SigmaLookup.eval_transfer u w (overQ P)
  have e : (fun j => liftQ u fun i => w i j)=![variableAt u q,variableAt u r] := by
    funext j
    fin_cases j <;> rfl
  rw [e] at v
  refine ⟨_,int_mem l (fun i => value P (q i) (r i)/(z i:ℤ)),?_⟩
  rw [v,variableAt,←map_mul]
  apply mk_eq_mk.mpr
  filter_upwards [h] with i hi
  unfold w
  rw [cast,Pi.mul_apply]
  exact_mod_cast (Int.mul_ediv_cancel' hi).symm

#print axioms inject
#print axioms cast
#print axioms divides
end
end SigmaResidueCount

/-! A bounded prime window sampled at positive density avoids every fixed nonzero congruence. -/

namespace SigmaResidueCount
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
open SigmaPrimeResidue MvPolynomial
open SigmaGenericPair (variableAt)
open SigmaTripleCharts (axes three)
open SigmaFourRelation (Three)
open SigmaTripleDensity (bounded Limit Mark uniform)
open SigmaSieve (Chain)
open SigmaDense (pull level Sample Unique support unique_chain)

variable {u : Ultrafilter ℕ} {N q a r b z c v f : ℕ → ℕ} {C m n i : ℕ}
variable {P : MvPolynomial (Fin 2) ℤ}

theorem excludes (l : Tendsto N u atTop) (cp : 0< C)
    (t : ∀ᶠ j in u,Three C (N j) (q j) (a j) (r j) (b j) (z j) (c j) (v j) (f j))
    (h : ∀ᶠ j in u,SigmaBracketBound.Window C (N j) (q j) (a j) (r j) (b j))
    (s : Sample u N q a) (np : P≠0) :
    ¬∀ᶠ j in u,(z j:ℤ)∣value P (q j) (r j) := by
  intro k
  have p := prime l (t.mono fun _ y => y.s.dst.lq.le) (t.mono fun _ y => y.s.dst.qp)
  obtain ⟨F,_,_,⟨ρ⟩⟩ := SigmaPrimeResidue.field p
  have i := three (SigmaJacobianClosure.independent l cp s h)
  have j := SigmaPrimeFace.window l cp t i ρ
  let x := ![variableAt u q,variableAt u r]
  have w : ∀ i,x i∈regular l := by
    intro y
    fin_cases y
    · exact nat_mem l q
    exact nat_mem l r
  obtain ⟨_,g,e⟩ := SigmaResidueTest.transfer ρ w (K:=⊤) (fun _ => IntermediateField.mem_top) (overQ P)
  apply inject np
  apply algebraicIndependent_iff.mp j
  exact e.symm.trans ((ρ.zero_iff g).mpr (divides k))

def mark (C : ℕ) (P : MvPolynomial (Fin 2) ℤ) : Mark := fun m n a q i =>
  bounded C m n a q i ∧ i+2< n ∧ q (i+2)≤ C*m ∧ (q (i+2):ℤ)∣value P (q i) (q (i+1))

lemma steps (g : Chain m n a q) (h : mark C P m n a q i) :
    Three C m (q i) (a i) (q (i+1)) (a (i+1)) (q (i+2)) (a (i+2))
      (q (i+3)) (a (i+3)) := by
  obtain ⟨⟨_,l,t,s,_⟩,k,j,_⟩ := h
  obtain ⟨_,_,ne,_,modz,_⟩ := g.1 (i+2) k.le
  exact ⟨⟨g.edge (by omega : i< n),g.edge (by omega : i+1< n),modz,l,t,s⟩,
    g.edge k,ne.symm,j⟩

#print axioms excludes
#print axioms steps
end
end SigmaResidueCount

/-! Count all positions satisfying a given nonzero congruence, uniformly over chains of arbitrary length. -/

namespace SigmaResidueCount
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
open SigmaPrimeResidue MvPolynomial
open SigmaGenericPair (variableAt)
open SigmaTripleCharts (axes three)
open SigmaFourRelation (Three)
open SigmaTripleDensity (bounded Limit Mark uniform)
open SigmaSieve (Chain)
open SigmaDense (pull level Sample Unique support unique_chain)

variable {u : Ultrafilter ℕ} {N q a r b z c v f : ℕ → ℕ} {C m n i : ℕ}
variable {P : MvPolynomial (Fin 2) ℤ}

theorem sparse (p : 0< C) (np : P≠0) (k : ℕ) :
    ∀ᶠ m in atTop,Limit (mark C P) k m := by
  apply SigmaTripleDensity.uniform k
  intro L A Q T h z
  have b (m) (i) (hi : i∈T m) := (z m i hi).1.1
  have uq : Unique T Q A :=
    unique_chain h 0 (fun m i hi => by have := b m i hi;omega)
  have ur : Unique T (fun m i => Q m (i+1)) (fun m i => A m (i+1)) :=
    unique_chain h 1 (fun m i hi => (b m i hi).le)
  by_contra y
  have g : ∃ᶠ m in atTop,m≤ k*(T m).card := by
    simpa only [Filter.Frequently,not_le] using y
  obtain ⟨u,l,_,f,w,s,_⟩ := SigmaDense.select p g uq ur (fun m i hi =>
    SigmaTripleDensity.window (h m ⟨i,hi⟩) (z m i hi).1)
  have j : ∀ᶠ i in u,i∈support T := f
  apply excludes l p (z:=pull (fun m i => Q m (i+2))) (c:=pull (fun m i => A m (i+2)))
    (v:=pull (fun m i => Q m (i+3))) (f:=pull (fun m i => A m (i+3))) _ w s np
  · exact j.mono fun i hi => (z _ _ hi).2.2.2
  exact j.mono fun i hi => steps (h _ ⟨_,hi⟩) (z _ _ hi)

theorem count (p : 0< C) (np : P≠0) (k : ℕ) :
    ∃ M,∀ m≥ M,∀ (L : ℕ) (a q : ℕ → ℕ) (T : Finset ℕ), Chain m L a q →
      (∀ i∈T,i+2< L ∧ q i≤ C*m ∧ a i≤ C*m ∧ q (i+1)≤ C*m ∧ a (i+1)≤ C*m ∧ q (i+2)≤ C*m) →
      (∀ i∈T,(q (i+2):ℤ)∣value P (q i) (q (i+1))) → k*T.card< m := by
  obtain ⟨M,h⟩ := eventually_atTop.1 (sparse p np k)
  refine ⟨M,fun m hm L a q T g b t => h m hm L a q T g ?_⟩
  intro i hi
  obtain ⟨e,v,x,y,j,f⟩ := b i hi
  exact ⟨⟨by omega,v,x,y,j⟩,e,f,t i hi⟩

#print axioms sparse
#print axioms count
end
end SigmaResidueCount
