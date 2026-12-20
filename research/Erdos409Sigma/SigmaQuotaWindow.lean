import SigmaQuotaHeight
import SigmaQuotaLocal
import SigmaQuotaCritical

/-! Only finitely many rational directions need a size interval for the prime split. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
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

structure Window (u : Ultrafilter ℕ) (M a q r y b : ℕ → ℕ) : Prop extends Data u M a q r y where
  pa : ∀ᶠ i in u,(a i).Prime
  bn : ∀ᶠ i in u,0< b i
  eq : output (N u a) (N u q) (N u r)=N u b*N u y^2
  ready : ∀ m n : ℤ,m.natAbs≤216 → n.natAbs≤216 → n≠0 →
    ∀ᶠ i in u,SigmaSpin.Room (-(m:ℚ)/n) (a i) (q i) (r i)

def Uniform (u : Ultrafilter ℕ) (M : ℕ → ℕ) (C : ℝ) :=
  1≤ C ∧ ∀ (ε : ℝ) (_ : 0<ε) (a q r y : ℕ → ℕ)
    (H : Subfield (U u)) (D : Derivation ℚ (U u) (U u)) (s : U u),
    Data u M a q r y → Motion H D s a q r y → Control M ε H D → Low u M ε s →
    Response M C ε H D s

lemma uniform (l : Tendsto M u atTop) : ∃ C,Uniform u M C := SigmaEcho.uniform l

lemma Row.derive (h : Row H D a q r) : D (N u r)=slope D r*N u r :=
  (div_mul_cancel₀ _ h.rnz).symm

lemma Row.critical (h : Row H D a q r) (g : Window u M a q r y b) (l : Tendsto M u atTop)
    (f : ∀ z∈H,D z∈H) (k : 1+slope D r≠0) (e : ε<1) (v : ¬Wins M H D ε) :
    Motion H.toSubfield D (slope D r) a q r y :=
  ⟨h.ma,h.mq,h.mr,H.div_mem (f _ h.mr) h.mr,k,h.motion,h.norm,h.derive,
    SigmaEcho.zero_at g.py g.eq,h.vanish l e g.py g.high g.bn g.eq v,
    f,h.localize l e g.py g.high v⟩

#print axioms Window
#print axioms Uniform
#print axioms uniform
#print axioms Row.derive
#print axioms Row.critical
end
end SigmaQuota
