import SigmaHarborMove

/-! A positive contribution gives a single replacement with height bounded in proportion to the selected charge. -/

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
variable {C p : ℝ} {S : Set (U u)}

lemma choose (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (g : SigmaQuota.Window u M a q r y b) (l : Tendsto M u atTop)
    (j : Uniform u M C) (m : 2≤ C) (n : N u r∉E.acl) (k : N u a∉E.acl)
    (e : 0<ε) (s : Earns M (line E (N u q)) D ε) :
    ∃ p : ℝ,0< p ∧ Earns M (line E (N u q)) D p ∧ Cheap l (2*C) E (N u q) p := by
  have b₀ : ∀ v,0< v → v<1 → Earns M (line E (N u q)) D v ∨ NewAxis M E q r C v :=
    fun _ p e => (SigmaQuota.result h f g l j p e n k).imp_left SigmaQuota.Wins.earns
  obtain ⟨t,_,d,_,_,_,_,_,x,_,_,cx,_,w⟩ := SigmaQuota.grid (h.zero M)
    (fun _ z => h.ceiling f g m z) b₀ e
  have u₀ : Earns M (line E (N u q)) D (max t ε) := by
    rcases le_total t ε with v|v
    · rwa [max_eq_right v]
    rwa [max_eq_left v]
  refine ⟨max t ε,e.trans_le (le_max_right ..),u₀,x,?_,?_,?_⟩
  · rw [←cx];exact enters _ _
  · rw [cx];exact enters _ _
  filter_upwards [w] with i v
  apply v.trans
  rw [show 2*C*(max t ε*rate M i)=C*((max t ε+max t ε)*rate M i) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add (le_max_left ..) (le_max_right ..)) (Real.log_natCast_nonneg _)) (by linarith)

#print axioms choose
end
end SigmaHarbor
