import SigmaHarborMove

/-! Any well-ordered sequence of legal additions has summable prices. -/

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

def Path (l : Tendsto M u atTop) (C : ℝ) (S : Set (U u)) (f : I → U u) (p : I → ℝ) :=
  ∀ i,Move l C (desk S f i) (f i) (p i)

omit [WellFoundedLT I] in
lemma Path.nonneg (h : Path l C S f p) (i : I) : 0≤ p i := (h i).paid.2.2.1

lemma Path.sum (h : Path l C S f p) (g : Fuel l S B) : Summable p := by
  choose d b n e using fun i => (h i).paid.2.2.2
  choose a m nz k r using e
  have t : SigmaFort.Track l S f d p a :=
    ⟨fun i => (h i).paid.1,fun i => (h i).paid.2.1,b,n,h.nonneg,m,nz,k,r⟩
  exact t.summable g

omit [LinearOrder I] [WellFoundedLT I] in
lemma high_finite (s : Summable p) : {i | 1≤ p i}.Finite := by
  have k := s.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  exact (mem_cofinite.mp k).subset fun i a => (show 1≤p i from a).not_gt

#print axioms Path
#print axioms Path.nonneg
#print axioms Path.sum
#print axioms high_finite
end
end SigmaHarbor
