import SigmaReefCredit

/-! An ordinary square split and a split with known product each contribute a full unit. -/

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
open IntermediateField
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}

def Single (u : Ultrafilter ℕ) (w : ℕ) (M x a c y b : ℕ → ℕ) :=
  ∀ᶠ i in u,SigmaCargo.Cell w (M i) (x i) (a i) (c i) (y i) (b i)

def Double (u : Ultrafilter ℕ) (w : ℕ) (M x a c y b : ℕ → ℕ) :=
  ∀ᶠ i in u,SigmaDuet.Cell w (M i) (x i) (a i) (c i) (y i) (b i)

lemma high (l : Tendsto M u atTop) (k : ∀ᶠ i in u,M i< y i) :
    ∀ᶠ i in u,1*rate M i≤ log (y i:ℝ) := by
  filter_upwards [l.eventually (eventually_gt_atTop 0),k] with i p e
  rw [one_mul]
  exact Real.log_le_log (by exact_mod_cast p) (by exact_mod_cast e.le)

lemma single (l : Tendsto M u atTop) (h : Single u w M x a c y b)
    (t : N u a*N u x^2∈E.acl) (g : N u c∈E.acl) (f : N u x∉E.acl) : Full l E := by
  have d : Fits u w M x (fun i => a i*x i) c y b :=
    h.mono fun _ k => SigmaAccord.single k.row k.pa.one_lt
  refine ⟨_,credit l d ?_ g f ?_ zero_le_one (high l (h.mono fun _ e => e.high))⟩
  · rwa [N_mul,mul_assoc,←sq]
  filter_upwards [h] with i e
  exact (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ e.ap).trans
    ((Nat.le_mul_of_pos_left _ e.cp).trans e.cap))

lemma double (l : Tendsto M u atTop) (h : Double u w M x a c y b)
    (t : N u x*N u a∈E.acl) (g : N u c∈E.acl) (f : N u x∉E.acl) : Full l E := by
  have d : Fits u w M x a c y b := h.mono fun _ k => SigmaAccord.paired k
  refine ⟨_,credit l d (by rwa [mul_comm]) g f ?_ zero_le_one (high l (h.mono fun _ e => e.high))⟩
  filter_upwards [h] with i e
  exact (Nat.le_mul_of_pos_right _ e.ap).trans ((Nat.le_self_pow (by decide : 2≠0) _).trans
    ((Nat.le_mul_of_pos_left _ e.cp).trans e.cap))

#print axioms Single
#print axioms Double
#print axioms single
#print axioms double
end
end SigmaReef
