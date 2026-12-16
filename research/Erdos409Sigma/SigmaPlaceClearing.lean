import SigmaPlaceUnit

/-! Clear subpower table denominators by a single scalar from the constant field. -/

namespace SigmaPlace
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

lemma clear_table (h : x∈ringAt l) :
    ∃ t : U u,t∈constants l ∧ t≠0 ∧ t*x∈regular l := by
  let m := fun i => (x.rep i).den
  have s : listed u N m := h
  have p : ∀ i,0 < m i := fun _ => Rat.den_pos _
  refine ⟨variableAt u m,?_,mk_ne_zero.mpr (.of_forall fun i =>
    Nat.cast_ne_zero.mpr (p i).ne'),?_⟩
  · refine SigmaTables.mem_constants.mpr ⟨?_,read_mk.mpr (s.1.map fun t => (t:ℚ))⟩
    obtain ⟨k,w⟩ := s.2
    apply mk_mem_bddHeight.mpr
    refine ⟨(k:ℝ),?_⟩
    filter_upwards [w] with i t
    rw [log_nat (p i).ne']
    exact log_power (p i) t
  have e : liftQ u (fun i => ((x.rep i).num:ℚ))=variableAt u m*x := by
    conv_rhs => rw [←mk_rep x,variableAt,←map_mul]
    apply mk_eq_mk.mpr
    exact .of_forall fun i => (Rat.den_mul_eq_num (x.rep i)).symm
  rw [←e]
  exact int_mem l (fun i => (x.rep i).num)

lemma const_inside (h : t∈constants l) : t∈belongs l a q :=
  (belongs l a q).algebraMap_mem ⟨_,h⟩

lemma Window.tangent_table (f : Window a q r b P Q) (s : x∈belongs l a q) (h : x∈ringAt l) :
    tangent r P Q x∈place u r := by
  obtain ⟨t,g,n,k⟩ := clear_table h
  have v := f.tangent_integral (mul_mem (const_inside g) s) k
  have m : tangent r P Q t=0 := (tangent r P Q).map_algebraMap ⟨_,g⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,m,mul_zero,add_zero] at v
  simpa only [inv_mul_cancel_left₀ n] using mul_mem (f.constant_inv g) v

#print axioms clear_table
#print axioms const_inside
#print axioms Window.tangent_table
end
end SigmaPlace
