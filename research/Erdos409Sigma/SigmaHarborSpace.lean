import SigmaHarborCompact
import SigmaHarborClosed

/-! A countably generated simultaneous field with a finite description relative to one short label. -/

namespace SigmaHarbor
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

lemma bounded (g : ∀ a∈S,a∈small (rate_top l)) {a : U u}
    (h : a∈cl S) : a∈small (rate_top l) := by
  have t : adjoin ℚ S≤(small (rate_top l)).toIntermediateField
      (fun _ => SubfieldClass.ratCast_mem _ _) := adjoin_le_iff.mpr g
  obtain ⟨P,m,e⟩ := mem_acl.mp h
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at e
  exact SigmaVojta.closed (rate_top l) (algebraMap (adjoin ℚ S) (U u))
    (fun a => t a.property) P m e

theorem space (l : Tendsto M u atTop) (g : Fuel l S B) (t : (Base l : Set (U u))⊆S) :
    ∃ T : Set (U u),T.Countable ∧
      (∀ a∈cl (S ∪ T),a∈small (rate_top l)) ∧
      Closed l (cl (S ∪ T)) ∧ Compact l S (cl (S ∪ T)) := by
  obtain ⟨C,k,j⟩ := SigmaQuota.ample l
  obtain ⟨I,_,_,f,p,a,d⟩ := stop g (2*C)
  have : Countable I := a.countable g
  refine ⟨Set.range f,Set.countable_range _,?_,d.closed k j ?_,a.compact (by linarith) g⟩
  · intro b m
    refine bounded (l:=l) ?_ m
    rintro x (b|⟨i,rfl⟩)
    · exact g.1 x b
    exact (a i).paid.1
  exact fun _ x => subset_adjoin ℚ _ (.inl (t x))

#print axioms bounded
#print axioms space
end
end SigmaHarbor
