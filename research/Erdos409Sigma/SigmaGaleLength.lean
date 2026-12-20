import SigmaGaleRadius

/-! For near-linear input, the shifted integer has arbitrarily small height at a sufficiently large exponent. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}

lemma ceiling {a m : ℕ} (p : 0< a) (q : 0< m) :
    log (next m a:ℝ)≤ log 2+max 0 (log a-log m) := by
  have h := log_le_nat (mul_pos q (Nat.succ_pos (a/m))) (show m*next m a≤2*max a m by
    rw [shifted _ _ q,gap];omega)
  unfold next
  push_cast at h ⊢
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  rcases le_total (a:ℝ) m with x|x
  · rw [max_eq_right x] at h
    linarith only [h,le_max_left (0:ℝ) (log a-log m)]
  rw [max_eq_left x] at h
  linarith only [h,le_max_right (0:ℝ) (log a-log m)]

lemma length (s : Seed l a) (p : 0<ε) (e : 1≤((k:ℝ)+1)*ε) (b : ℕ) :
    ∀ᶠ i in u,log (next (modAt k b (V i)) (a i):ℝ)≤3*(ε*rate V i) := by
  filter_upwards [s.pos,SigmaDouble.nat_bound s.size p s.pos,
    Tiny.const (rate_top l) (log 2) ε p,l.eventually (eventually_gt_atTop 0)]
    with i v h g t
  refine (ceiling v (positive k b (V i))).trans ?_
  have d : 0≤ε*rate V i := mul_nonneg p.le (Real.log_natCast_nonneg _)
  have j := close b e t
  unfold rate at *
  rw [add_max]
  exact max_le (by linarith) (by linarith)

#print axioms ceiling
#print axioms length
end
end SigmaGale
