import SigmaEchoExclude

/-! An element of the test space divisible by 217 copies of any vanishing local element is zero. -/

namespace SigmaEcho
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
open SigmaContact (Flow ShortOrder box powers source output Resonance)
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w : U u} {c d : ℝ} {p : ∀ᶠ i in u,(y i).Prime}
variable {H F : Subfield (U u)} {K : Subring (U u)} {T : ℕ → ℝ}
variable {D : U u → U u}

lemma no_power (p : ∀ᶠ i in u,(y i).Prime) (b : ∀ᶠ i in u,M i≤ y i)
    (k : K≤ place u y) {X t : K} (n : X≠0) (h : Short l (216*(1001/1000)) X.val)
    (v : Vanishes u y t.val) : ¬t^217∣X := by
  rintro ⟨r,e⟩
  apply h.exclude p b (fun g => n (Subtype.ext g))
  rw [e,Subring.coe_mul,Subring.coe_pow,mul_div_right_comm,←div_pow]
  exact mul_mem (pow_mem v _) (k r.property)

lemma either (p : ∀ᶠ i in u,(y i).Prime) (m : ∀ᶠ i in u,(q i).Prime)
    (s : ∀ᶠ i in u,(r i).Prime) (d : ∀ᶠ i in u,q i≠r i) :
    ¬Vanishes u y (N u q) ∨ ¬Vanishes u y (N u r) := by
  by_cases t : ∀ᶠ i in u,q i≠y i
  · exact .inl (SigmaSpin.one_alive p m t)
  right
  apply SigmaSpin.one_alive p s
  filter_upwards [d,Ultrafilter.eventually_not.mpr t] with i g h
  exact (not_not.mp h) ▸ g.symm

lemma zero_at (p : ∀ᶠ i in u,(y i).Prime)
    (e : x=N u b*N u y^2) : Vanishes u y x := by
  unfold Vanishes
  rw [e,pow_two,←mul_assoc,mul_div_cancel_right₀ _ (show N u y≠0 from prime_nz p)]
  exact mul_mem (nat_place ..) (nat_place ..)

#print axioms no_power
#print axioms either
#print axioms zero_at
end
end SigmaEcho
