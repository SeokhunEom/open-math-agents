import SigmaBaySegment

/-! At the original level or a close lower level the starting height has leading coefficient at most five. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaFoam (Start Trace)
open SigmaOrbit (boundedHeight)
open SigmaGale (AtMost)
open SigmaDune (Seed base)
open SigmaDenominators (nat_mem)
open Polynomial
open Real (log)
variable {J : ℕ → ℤ[X]} {C : ℕ → ℤ}

lemma cap (s : Sample u x V H K p) (k : ℕ) :
    ∀ᶠ i in u,x (p i)^k≤ V i^(5*k+1) := by
  obtain ⟨E,d,q⟩ := fifth s
  filter_upwards [d k,q] with i t a
  apply (Nat.pow_le_pow_left a _).trans
  rw [mul_pow,←pow_mul,pow_succ]
  exact Nat.mul_le_mul_left _ t

lemma power (l : Tendsto V u atTop) (r : ∀ᶠ i in u,0< a i)
    (e : ∀ k : ℕ,∀ᶠ i in u,a i^k≤ V i^(d*k+1)) :
    AtMost l d (N u a) := by
  refine ⟨nat_mem l a,?_⟩
  intro ε t
  obtain ⟨k,b⟩ := exists_nat_gt (1/ε)
  have h := (div_lt_iff₀ t).mp b
  have hp : (0:ℝ)< k := by nlinarith
  filter_upwards [e k,r,l.eventually (eventually_gt_atTop 0),
    eventually_rep_mk u (fun i => (a i:ℚ))] with i g p v q
  change height ((liftQ u (fun i => (a i:ℚ))).rep i) - _ ≤ _
  rw [show (liftQ u (fun i => (a i:ℚ))).rep i=(a i:ℚ) from q,log_nat p.ne',rate]
  have y := Real.log_le_log (show (0:ℝ)<(a i:ℝ)^k by positivity)
    (show (a i:ℝ)^k≤(V i:ℝ)^(d*k+1) by exact_mod_cast g)
  rw [Real.log_pow,Real.log_pow] at y
  push_cast at y
  apply le_of_mul_le_mul_left _ hp
  linarith only [y,mul_le_mul_of_nonneg_right h.le (Real.log_natCast_nonneg (V i))]

lemma initial (s : Sample u x V H K p) : AtMost s.top 5 (N u (origin x p)) :=
  power (a := origin x p) s.top (.of_forall fun _ => zero_lt_one.trans (s.chain.gt _)) (fun k => cap (p := p) (x := x) s k)

#print axioms cap
#print axioms power
#print axioms initial
end
end SigmaBay
