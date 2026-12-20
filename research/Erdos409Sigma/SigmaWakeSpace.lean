import SigmaWakeClosed

/-! A countably generated extension closed under polynomial and prime transitions, with short-label recovery. -/

namespace SigmaWake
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
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {f : I → U u} {p : I → ℝ}
variable {C B : ℝ} {S : Set (U u)}
open SigmaLookup (Short lookup)
open SigmaTri (cl)
variable {L : ℕ → ℕ} {T : Set (U u)} {m : ℕ} {d : I → U u} {h : I → ℝ}
open SigmaHarbor (Closed Restorable Compact Done)
variable {P : Polynomial ℚ}

theorem space (l : Tendsto M u atTop) (g : Fuel l S B) (t : (Base l : Set (U u))⊆S) :
    ∃ T : Set (U u),T.Countable ∧
      (∀ a∈cl (S ∪ T),a∈small (rate_top l)) ∧
      Strong l (cl (S ∪ T)) ∧ Compact l S (cl (S ∪ T)) := by
  obtain ⟨C,k,j⟩ := SigmaQuota.ample l
  obtain ⟨I,_,_,f,p,a,d⟩ := SigmaHarbor.stop g (2*C)
  have : Countable I := a.countable g
  refine ⟨Set.range f,Set.countable_range _,?_,strong d k j ?_,a.compact (by linarith) g⟩
  · intro b m
    refine SigmaHarbor.bounded (l:=l) ?_ m
    rintro x (b|⟨i,rfl⟩)
    · exact g.1 x b
    exact (a i).paid.1
  exact fun _ x => subset_adjoin ℚ _ (.inl (t x))

theorem seed (l : Tendsto M u atTop) {X : ℕ → ℕ} (b : ∀ᶠ j in u,0< X j ∧ X j≤ M j^n) :
    ∃ E : IntermediateField ℚ (U u),N u X∈E ∧ (Base l : Set (U u))⊆E ∧
      (∀ a∈E,a∈small (rate_top l)) ∧ Strong l E ∧ Restorable l (N u X) E := by
  let S := insert (N u X) (Base l : Set (U u))
  obtain ⟨T,_,d,g,h⟩ := space l (SigmaSequence.seed l b) (Set.subset_insert _ _)
  let E := cl (S ∪ T)
  have r : S⊆(E : Set (U u)) := fun _ e => le_acl _ (subset_adjoin ℚ _ (.inl e))
  refine ⟨E,r (Set.mem_insert ..),fun _ a => r (.inr a),d,g,?_⟩
  intro m
  obtain ⟨W,L,t,k,p,q⟩ := h m
  have a : (Base l:Set (U u)) ⊆ (lookup l L:Set (U u)) :=
    fun x e => (lookup l L).algebraMap_mem (⟨x,e⟩ : Base l)
  change E≤ cl (insert (N u X) (Base l : Set (U u)) ∪ W ∪ (lookup l L : Set (U u))) at q
  rw [Set.insert_union,Set.insert_union,Set.union_right_comm,Set.union_eq_self_of_subset_left a] at q
  exact ⟨W,L,t,k,p,q⟩

#print axioms space
#print axioms seed
end
end SigmaWake
