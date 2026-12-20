import SigmaCleanGrowthEventual

/-! The Jacobian is integral at the next prime over a wider cofactor range. -/

namespace SigmaCapacity
open SigmaPlace hiding Window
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}

structure Window {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (a q r b : ℕ → ℕ) (P Q : Partial l) : Prop where
  step : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)
  many : Broad u N (input a q)
  free : AlgebraicIndependent (lookup l plain) (pair u a q)
  basis : axes P Q (pair u a q)
  room : ∃ ε : ℝ,0 < ε ∧ ∀ᶠ i in u,rate a i+rate q i-rate r i ≤ (2-ε)*rate N i
  next : variableAt u r ∈ belongs l a q

variable (f : Window a q r b P Q)
include f

lemma Window.prime : ∀ᶠ i in u,(r i).Prime := f.step.mono fun _ h => h.dst.qp

lemma Window.output : variableAt u b∈belongs l a q :=
  out_mem f.step (source_mem l a q true) (source_mem l a q false) f.next

lemma Window.clear (s : x∈belongs l a q) (t : y∈belongs l a q)
    (hx : x∈regular l) (hy : y∈regular l) :
    jac P Q (variableAt u r) x y ∈ place u r := by
  by_cases g : jac P Q (variableAt u r) x y=0
  · rw [g];exact zero_mem _
  obtain ⟨ε,t₀,w⟩ := f.room
  have e := (components f.step f.many f.free f.basis (mem_acl.mp s) (mem_acl.mp t)
    hx hy rfl g).1 (ε/2) (by linarith only [t₀])
  apply mem_place.mpr
  filter_upwards [e,f.step,w,(rate_top l).eventually (eventually_gt_atTop 0)]
    with i p h k v
  apply h.dst.qp.coprime_iff_not_dvd.mpr
  intro d
  have m := log_le_nat h.src.scale (h.dst.lq.le.trans (Nat.le_of_dvd (Rat.den_pos _) d))
  unfold rate at p k v
  linarith only [p,k,v,m,mul_pos t₀ v]

#print axioms Window.prime
#print axioms Window.output
#print axioms Window.clear
end
end SigmaCapacity
