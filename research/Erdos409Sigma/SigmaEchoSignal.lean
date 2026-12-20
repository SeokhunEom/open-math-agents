import SigmaEchoRing
import SigmaEchoOperator

/-! A relation in the test ring produces a nonzero logarithmic coefficient in the original field. -/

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

def Signal (F : Subfield (U u)) (D : U u → U u) (s : U u) :=
  ∃ m n : ℤ,m.natAbs≤216 ∧ n.natAbs≤216 ∧ (m≠0 ∨ n≠0) ∧
    ∃ c∈F,c≠0 ∧ D c=((m:U u)+n*s)*c

lemma Operates.signal [Algebra F K] (h : Operates F K D)
    (i : ∀ t : F,(algebraMap F K t).val=t.val)
    {s : F} (r : Resonance h.op s 216) : Signal F D s.val := by
  obtain ⟨m,n,a,b,v,c,k,z⟩ := r
  refine ⟨m,n,a,b,v,c.val,c.property,(fun g => k (Subtype.ext g)),?_⟩
  have e := congrArg Subtype.val z
  change D (algebraMap F K c).val=(algebraMap F K _).val at e
  rw [i,i] at e
  change D c.val=F.subtype (((m:F)+n*s)*c) at e
  simpa only [map_mul,map_add,map_intCast] using! e

lemma compatible (A Q R : K) :
    (output A Q R).val=output A.val Q.val R.val ∧
    (source A Q R).val=source A.val Q.val R.val := by
  exact ⟨rfl,rfl⟩

#print axioms Signal
#print axioms Operates.signal
#print axioms compatible
end
end SigmaEcho
