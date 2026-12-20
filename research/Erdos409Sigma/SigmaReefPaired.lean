import SigmaReefKnown

/-! If the nonsquare factor is present, a new square prime is a full unit of income. -/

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

lemma lower_root (l : Tendsto M u atTop) (g : Triples u w M x a q y b)
    (h : normal u x a q∈E.acl) (s : ¬Full l E) (e : N u a∈E.acl)
    (d : ∀ᶠ i in u,x i< q i) : N u x∈E.acl ∧ N u q∈E.acl := by
  have t := product g h e
  have b₀ : N u (fun i => a i+1)∈E.acl := by
    rw [N_add,one]
    exact add_mem e (one_mem _)
  have f : N u x∈E.acl := by
    by_contra z
    exact s (double (w:=w) (y:=y) (b:=b) l
      ((g.and d).mono fun _ k => SigmaAccord.convert_cell k.1 k.2) t b₀ z)
  have j : N u x≠0 := prime_nz (g.mono fun _ p => p.px)
  have m := E.acl.div_mem t f
  rw [mul_div_cancel_left₀ _ j] at m
  exact ⟨f,m⟩

lemma paired (l : Tendsto M u atTop) (g : Triples u w M x a q y b)
    (h : normal u x a q∈E.acl) (s : ¬Full l E) (e : N u a∈E.acl) :
    N u x∈E.acl ∧ N u q∈E.acl := by
  by_cases t : ∀ᶠ i in u,x i< q i
  · exact lower_root l g h s e t
  have r := Ultrafilter.eventually_not.mpr t
  rw [normal_swap] at h
  exact (lower_root l g.swap h s e ((g.and r).mono fun _ p =>
    lt_of_le_of_ne (not_lt.mp p.2) p.1.qx)).symm

#print axioms lower_root
#print axioms paired
end
end SigmaReef
