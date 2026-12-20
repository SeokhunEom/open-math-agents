import SigmaVolume3Total

/-! Pass a local lower bound for finitely many tests to the relative budget. -/

namespace SigmaVolume3
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

open SigmaDouble (expense)
variable {A I B : Type} [Fintype A] [Fintype I] [Fintype B]
variable {s : ℕ → A → ℕ} {f : ℕ → I → B → Fin 3 → ℚ} {g : ℕ → I → B → ℚ}
variable {r : ℕ → I → ℝ} {H : ℕ → ℝ} {ε : ℝ}

structure Profit (x : B → Fin 3 → ℚ) (y : B → ℚ) (r : ℝ) : Prop where
  nx : ∀ b j,x b j≠0
  ny : ∀ b,y b≠0
  local_est : ∃ p : Place ℚ → ℝ,HasMean p r ∧
    ∀ v,∃ b,p v ≤ log (v.abv (y b)) - penalty v (x b)

def lifts (v : Ultrafilter ℕ) (f : ℕ → I → B → Fin 3 → ℚ) :=
  fun i t j => liftQ v (fun n => f n i t j)

def ratios (v : Ultrafilter ℕ) (g : ℕ → I → B → ℚ) :=
  fun i t => liftQ v (fun n => g n i t)

lemma transfer (h : ∀ᶠ n in v,∀ i,Profit (f n i) (g n i) (r n i))
    (m : ∀ᶠ n in v,∀ j,0<s n j)
    (b : Budget v H (join (Z v s) (lifts v f)) (volume (Z v s) (ratios v g))) (p : 0<ε) :
    ∀ᶠ n in v,(∑ i,r n i) - expense (s n) ≤ charge ℚ ℚ + ε*H n := by
  have y : ∀ᶠ n in v,∀ t j,join (rat (s n)) (f n) t j =
      (join (Z v s) (lifts v f) t j).rep n := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun j => mk_eq_iff.mp ?_
    rcases j with j|⟨i,j⟩ <;> rfl
  have z : ∀ᶠ n in v,∀ t,volume (rat (s n)) (g n) t =
      (volume (Z v s) (ratios v g) t).rep n :=
    eventually_all.mpr fun t => mk_eq_iff.mp (liftvol (u:=v) (fun n => rat (s n)) g t).symm
  filter_upwards [y,z,h,m,b ε p] with n u w a' d e
  choose q l j using fun i => (a' i).local_est
  refine total d _ _ q _ (fun i => (a' i).nx) (fun i => (a' i).ny) l j ?_
  intro sel
  have t := e sel
  simp only [←u,←w] at t
  exact t

#print axioms transfer
end
end SigmaVolume3
