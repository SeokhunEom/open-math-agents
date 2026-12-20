import SigmaEchoControl

/-! A fixed bound for the archimedean part of height survives addition at negligible denominator cost. -/

namespace SigmaEcho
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

def Short (l : Tendsto M u atTop) (c : ℝ) (x : U u) :=
  x∈regular l ∧ Tiny u (rate M) (fun i => size (x.rep i) - c*rate M i)

lemma short_mk {f : ℕ → ℚ} : Short l c (liftQ u f) ↔
    liftQ u f∈regular l ∧ Tiny u (rate M) (fun i => size (f i) - c*rate M i) := by
  apply and_congr_right
  intro _
  unfold Tiny
  exact forall_congr' fun _ => forall_congr' fun _ =>
    eventually_congr ((eventually_rep_mk u f).mono fun _ h => by simp only [liftQ,h])

lemma Short.height (h : Short l c x) :
    Tiny u (rate M) (fun i => OAI.NumberTheory.Transcendence.Arith.height (x.rep i)-c*rate M i) := by
  have a := Tiny.add (mem_regular.mp h.1) h.2
  simpa only [split_height,den_eq,add_sub_assoc] using a

lemma Short.add (hx : Short l c x) (hz : Short l c z) : Short l c (x+z) := by
  have m := add_mem hx.1 hz.1
  rw [←mk_rep x,←mk_rep z,←map_add]
  apply short_mk.mpr
  refine ⟨by rwa [map_add,mk_rep,mk_rep],?_⟩
  intro ε e
  have p : 0<ε/2 := by positivity
  filter_upwards [hx.2 _ p,hz.2 _ p,Tiny.const (rate_top l) (log 2) _ p] with i a b h
  have g := size_sub (x.rep i) (-z.rep i)
  rw [sub_neg_eq_add,show size (-z.rep i)=size (z.rep i) by
    rw [size,size,Rat.cast_neg,←Real.log_abs,abs_neg,Real.log_abs]] at g
  rw [Pi.add_apply]
  rcases max_choice (size (x.rep i)) (size (z.rep i)) with j|j <;> rw [j] at g <;>
    linarith only [a,b,h,g]

#print axioms Short
#print axioms short_mk
#print axioms Short.height
#print axioms Short.add
end
end SigmaEcho
