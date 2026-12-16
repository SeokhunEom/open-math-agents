import SigmaSurfaceRankLogarithmic

/-! The same Jacobian is integral at the simple prime of the output. -/

namespace SigmaBothPlaces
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
open SigmaPlace
open Polynomial
open SigmaLogarithm (tangentAt)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
variable (f : Window a q r b P Q)

include f

lemma prime : ∀ᶠ i in u,(b i).Prime := f.step.mono fun _ h => h.dst.ap

lemma clear (s : x∈belongs l a q) (t : y∈belongs l a q)
    (hx : x∈regular l) (hy : y∈regular l) :
    jac P Q (variableAt u r) x y ∈ place u b := by
  by_cases g : jac P Q (variableAt u r) x y=0
  · rw [g];exact zero_mem _
  have e := (components f.step f.many f.free f.basis (mem_acl.mp s) (mem_acl.mp t)
    hx hy rfl g).1 (1/6) (by norm_num)
  apply mem_place.mpr
  filter_upwards [e,f.step,f.room,(rate_top l).eventually (eventually_gt_atTop 0)]
    with i p h k v
  apply h.dst.ap.coprime_iff_not_dvd.mpr
  intro d
  have m := log_le_nat h.src.scale (h.dst.la.le.trans (Nat.le_of_dvd (Rat.den_pos _) d))
  unfold rate at p k v
  linarith only [p,k,v,m]

lemma test : tangentAt r b P Q (variableAt u q)/variableAt u b ∉ place u b := by
  intro s
  have z : variableAt u q ∈ belongs l a q := source_mem l a q false
  have j := clear f f.next z (nat_mem l r) (nat_mem l q)
  have h : (variableAt u (SigmaThreeMin.phi ∘ q))⁻¹∈place u b :=
    nat_inverse (f.step.mono fun _ t => t.unit_b.1.symm)
      (.of_forall fun _ => by simp [SigmaThreeMin.phi])
  apply no_inverse (prime f)
  have n := prime_nz (prime f)
  have hn : variableAt u (SigmaThreeMin.phi ∘ q) ≠ 0 :=
    mk_ne_zero.mpr (.of_forall fun _ => Nat.cast_ne_zero.mpr (by simp [SigmaThreeMin.phi]))
  rw [tangentAt,eval_coord] at s
  convert mul_mem (add_mem (mul_mem (nat_place u b r) s)
    (mul_mem (show (2:U u)∈place u b by simp) j)) h using 1
  rw [←div_eq_mul_inv,eq_div_iff hn,←f.identity,tangent_apply]
  unfold jac
  field_simp

#print axioms prime
#print axioms clear
#print axioms test
end
end SigmaBothPlaces
