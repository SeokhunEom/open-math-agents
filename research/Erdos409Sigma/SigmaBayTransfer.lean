import SigmaBayPower

/-! A coefficient-one logarithmic height bound transfers across adjacent levels. -/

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

lemma near_power (l : Tendsto V u atTop) (r : ∀ᶠ i in u,0< a i)
    (h : boundedHeight l (rate V) (N u a)) (k : ℕ) :
    ∀ᶠ i in u,a i^k≤ V i^(k+1) := by
  rcases k with _|k
  · simpa using l.eventually (eventually_ge_atTop 1)
  have e := SigmaDenominators.fits_mk.mp h.2
  filter_upwards [e (1/((k:ℝ)+1)) (by positivity),r,l.eventually (eventually_gt_atTop 0)]
    with i b t v
  rw [log_nat t.ne',rate,div_mul_eq_mul_div,one_mul] at b
  have y := (le_div_iff₀' (by positivity : (0:ℝ)< k+1)).mp b
  have j : (a i:ℝ)^(k+1)≤(V i:ℝ)^(k+1+1) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    linarith only [y]
  exact_mod_cast j

lemma close_size (l : Tendsto V u atTop) (c : Close u V W)
    (r : ∀ᶠ i in u,0< a i) (h : boundedHeight l (rate V) (N u a)) :
    boundedHeight c.top (rate W) (N u a) := by
  suffices AtMost c.top 1 (N u a) by simpa [AtMost] using this
  apply power c.top r
  intro k
  filter_upwards [near_power l r h (k*2),c.near (k*2+1)] with i v u₀
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,←pow_mul,show (1*k+1)*2=k*2+1+1 by omega]
  exact v.trans u₀

#print axioms near_power
#print axioms close_size
end
end SigmaBay
