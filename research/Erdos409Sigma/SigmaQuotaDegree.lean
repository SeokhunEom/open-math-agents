import SigmaQuotaPreserve

/-! One fixed power gap suffices for all possible integer corrections. -/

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

open Finset
open SigmaSpin (level)
def directions (N : ℕ) := (Icc (-(N:ℤ)) N) ×ˢ (Icc (-(N:ℤ)) N)

lemma upper (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℕ) :
    ∃ d : ℕ,1000≤d ∧ ∀ x∈s,f x≤d :=
  ⟨max 1000 (s.sup f),le_max_left ..,fun _ h => (le_sup (f:=f) h).trans (le_max_right ..)⟩

lemma finite_bound (N : ℕ) (f : ℤ × ℤ → ℕ) :
    ∃ d : ℕ,1000≤d ∧ ∀ m n : ℤ,m.natAbs≤N → n.natAbs≤N → f (m,n)≤d := by
  obtain ⟨d,p,v⟩ := upper (directions N) f
  refine ⟨d,p,?_⟩
  intro m n p q
  have h : (m,n)∈directions N := by
    rw [directions,mem_product,mem_Icc,mem_Icc]
    omega
  exact v (m,n) h

def gap (z : ℤ × ℤ) := level (-(z.1:ℚ)/z.2)+1
def degree : ℕ := Classical.choose (finite_bound 216 gap)
lemma floor_degree : 1000≤degree := (Classical.choose_spec (finite_bound 216 gap)).1
lemma degree_pos : 0<degree := lt_of_lt_of_le (by decide : 0<1000) floor_degree

lemma degree_le {m n : ℤ} (p : m.natAbs≤216) (q : n.natAbs≤216) :
    level (-(m:ℚ)/n)+1≤degree := (Classical.choose_spec (finite_bound 216 gap)).2 m n p q

lemma weaken {m a k d : ℕ} (p : 0< m) (n : 0< d) (v : k≤ d) (h : a^d≤ m^(d+1)) :
    a^k≤ m^(k+1) := by
  apply le_of_pow_le_pow_left₀ n.ne' (Nat.zero_le _) 
  rw [←pow_mul,mul_comm k,pow_mul,←pow_mul m]
  apply (Nat.pow_le_pow_left h k).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right p (by nlinarith)

#print axioms directions
#print axioms upper
#print axioms finite_bound
#print axioms gap
#print axioms degree
#print axioms floor_degree
#print axioms degree_pos
#print axioms degree_le
#print axioms weaken
end
end SigmaQuota
