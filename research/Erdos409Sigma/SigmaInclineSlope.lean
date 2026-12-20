import SigmaInclineRates

/-! A new repeated prime and an algebraic partner have a canonical relative slope along the new axis. -/

namespace SigmaIncline
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}
variable {I A J : Type} [Fintype I] [Fintype A]
variable {z : A → U u} {x : I → U u} {f g : I → J → U u}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)}
variable [LinearOrder I]
variable {R B : I → U u}

def slope (D : A ⊕ I → Derivation ℚ (U u) (U u)) (x R : I → U u) (i : I) :=
  x i*ld (D (.inr i)) (R i)

structure Layer (z : A → U u) (x R B : I → U u) : Prop where
  rne : ∀ i,R i≠0
  bne : ∀ i,B i≠0
  known : ∀ i,B i*(x i*R i)^2 ∈ cl (prior z x i)
  dep : ∀ i,R i∈cl (insert (x i) (prior z x i))

omit [Fintype I] [Fintype A] in
lemma Layer.later (h : Layer z x R B) {i j} (t : j< i) :
    R j∈cl (prior z x i) := by
  refine acl_mono (adjoin.mono ℚ _ _ ?_) (h.dep j)
  rintro _ (rfl|e|⟨k,u,rfl⟩)
  · exact .inr ⟨j,t,rfl⟩
  · exact .inl e
  exact .inr ⟨k,lt_trans u t,rfl⟩

omit [Fintype I] [Fintype A] in
lemma Layer.hull (h : Layer z x R B) (i) : R i∈Hull (Sum.elim z x) := by
  refine acl_mono (adjoin.mono ℚ _ _ ?_) (h.dep i)
  rintro _ (rfl|⟨k,rfl⟩|⟨k,_,rfl⟩)
  · exact ⟨.inr i,rfl⟩
  · exact ⟨.inl k,rfl⟩
  exact ⟨.inr k,rfl⟩

omit [Fintype I] [Fintype A] in
lemma Layer.rule (h : Layer z x R B) (ax : Coordinates (Sum.elim z x) D)
    (i j) (t : j≤ i) :
    ld (D (.inr i)) (R j)=slope D x R j*ld (D (.inr i)) (x j) := by
  have e : D (.inr i) (x j)=if i=j then 1 else 0 := by
    simpa only [Sum.inr.injEq,Sum.elim_inr] using ax.dual (.inr i) (.inr j)
  rcases t.eq_or_lt with rfl|t
  · have n : x j≠0 := ax.ai.ne_zero (.inr j)
    unfold slope
    unfold ld
    rw [e,ite_eq_left rfl]
    field_simp
  have a : D (.inr i) (R j)=0 := by
    apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp (h.later t))
    rintro _ (⟨k,rfl⟩|⟨k,r,rfl⟩)
    · simpa only [Sum.elim_inl,reduceCtorEq,↓reduceIte] using ax.dual (.inr i) (.inl k)
    have n : i≠k := (show k< i from r).ne'
    simpa only [Sum.elim_inr,Sum.inr.injEq,n,↓reduceIte] using ax.dual (.inr i) (.inr k)
  rw [ld,a,zero_div,ld,e,ite_eq_right t.ne',zero_div,mul_zero]

omit [Fintype I] [Fintype A] in
lemma Layer.along (h : Layer z x R B) (ax : Coordinates (Sum.elim z x) D) :
    Along D x (fun i => point (x i) (R i) (B i) (slope D x R i))
      (fun i => ratio (slope D x R i)) := by
  intro i j l t
  exact rates _ (ax.ai.ne_zero (.inr j) : x j≠0) (h.rne j) (h.bne j)
    (SigmaCargo.constant ax h.known _ _ l) (h.rule ax i j l) t

#print axioms Layer.later
#print axioms Layer.hull
#print axioms Layer.rule
#print axioms Layer.along
end
end SigmaIncline
