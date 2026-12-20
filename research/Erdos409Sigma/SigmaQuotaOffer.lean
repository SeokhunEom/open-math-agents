import SigmaEchoUniform

/-! A normalized row takes the best of three prime charts and one auxiliary logarithmic derivative. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}

abbrev Slot := Option Mode

def Wins (M : ℕ → ℕ) (H : IntermediateField ℚ (U u)) (D : Derivation ℚ (U u) (U u)) (ε : ℝ) :=
  ∃ f : Slot → U u,(∀ j,f j∈H) ∧ (∀ j,f j≠0) ∧ (∀ j,ld D (f j)≠0) ∧
    ∀ᶠ i in u,∃ t,ε*rate M i< t ∧ Admits f (fun j => ld D (f j)) i t

structure Row (H : IntermediateField ℚ (U u)) (D : Derivation ℚ (U u) (U u))
    (a q r : ℕ → ℕ) : Prop where
  good : ∀ᶠ i in u,Split (q i) (r i) (a i)
  mq : N u q∈H
  mr : N u r∈H
  ma : N u a∈H
  fixed : D (source (N u a) (N u q) (N u r))=0
  norm : D (N u q)=N u q

abbrev slope (D : Derivation ℚ (U u) (U u)) (r : ℕ → ℕ) := ld D (N u r)

variable (h : Row H D a q r)
include h

lemma Row.qnz : N u q≠0 := prime_nz (h.good.mono fun _ t => t.pq)
lemma Row.rnz : N u r≠0 := prime_nz (h.good.mono fun _ t => t.pr)
lemma Row.anz : N u a≠0 :=
  mk_ne_zero.mpr (h.good.mono fun _ t => Nat.cast_ne_zero.mpr t.pos.ne')

lemma Row.normed : ld D (N u q)=1 := by rw [ld,h.norm,div_self h.qnz]

lemma Row.factor : ld D (N u r)=slope D r*ld D (N u q) := by rw [h.normed,mul_one]

lemma Row.motion : D (N u a)=(-2*(1+slope D r))*N u a := by
  have e := SigmaIncline.relative D h.qnz h.rnz h.anz h.fixed h.factor
  rw [h.normed,mul_one,ld] at e
  exact (div_eq_iff h.anz).mp e

#print axioms Wins
#print axioms Row.qnz
#print axioms Row.rnz
#print axioms Row.anz
#print axioms Row.normed
#print axioms Row.factor
#print axioms Row.motion
end
end SigmaQuota
