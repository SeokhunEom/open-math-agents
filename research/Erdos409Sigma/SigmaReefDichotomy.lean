import SigmaReefPaired

/-! Without a paid step or a free step followed by a paid step, only a one-dimensional fresh split can escape. -/

namespace SigmaReef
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
open SigmaAccord (Chart Row Pays point factor)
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

lemma partner (l : Tendsto M u atTop) (g : Triples u w M x a q y b)
    (h : normal u x a q∈E.acl) (s : ¬Extra l E)
    (m : N u a∉E.acl) (v : N u x∉E.acl) : N u q∈line E (N u x) := by
  let F := E.adjoinSet {N u a}
  have d : ¬Full l F := fun z => s ⟨_,free l g h m,z⟩
  obtain ⟨b,e⟩ := paired l g (acl_mono (le_adjoinSet E {N u a}) h) d
    (enters E (N u a))
  rw [SigmaQuota.exchange b v]
  exact e

theorem dichotomy (l : Tendsto M u atTop) (g : Triples u w M x a q y b)
    (h : normal u x a q∈E.acl) (s : ¬Full l E) (t : ¬Extra l E) :
    (N u a∈E.acl ∧ N u x∈E.acl ∧ N u q∈E.acl) ∨ SigmaFerry.Fresh E a x q := by
  by_cases m : N u a∈E.acl
  · exact .inl ⟨m,paired l g h s m⟩
  have f : N u q∉E.acl := fun e => m (left l g h s e).2
  have v : N u x∉E.acl := fun e =>
    m (left l g.swap ((normal_swap u x a q) ▸ h) s e).2
  exact .inr ⟨h,partner l g h t m v,v,m,f⟩

#print axioms partner
#print axioms dichotomy
end
end SigmaReef
