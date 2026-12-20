import SigmaJac3Cofactors

/-! Choose commuting partial derivatives fixing all bounded-height table constants. -/

namespace SigmaJac3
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
open SigmaVolume3 (field cube Good Dual Works Rule plot dets)
open SigmaThreeMin (Step)
open SigmaLocal3 (Valid Mode input stage slope price gross score)
open SigmaCorrespondence (phi)
open SigmaBorder (High Scale Order)
open SigmaPlace (prime_nz)
open SigmaExcess (den_eq)
variable {a q r b z c t : ℕ → ℕ} {D : Fin 3 → Partial l} {X : Fin 3 → U u}
variable {x y w Y : U u} {k K : ℕ} {ε α β γ : ℝ}


theorem dual_exists {f : ℕ → Fin 3 → ℕ}
    (ai : AlgebraicIndependent (constants l) (coords u f)) :
    ∃ D : Fin 3 → Partial l,Dual D f ∧ Function.Commute (D 0) (D 1) := by
  obtain ⟨S,i,h⟩ := exists_isTranscendenceBasis_superset ai.to_subtype_range
  let k (b : Fin 3) : S := ⟨coords u f b,i ⟨b,rfl⟩⟩
  let w (b : Fin 3) (s : S) := if coords u f b=s.val then (1:U u) else 0
  choose D d using fun b => exists_derivation h.1 (w b)
  refine ⟨D,?_,?_⟩
  · intro b j
    have r := d b (k j)
    simpa only [w,k,ai.injective.eq_iff] using r
  have h₀ : ⁅D 0,D 1⁆=0 := by
    apply deriv_ext h
    intro s
    rw [Derivation.commutator_apply,d,d]
    unfold w
    split_ifs <;> simp
  intro x
  apply sub_eq_zero.mp
  rw [←Derivation.commutator_apply,h₀]
  rfl

lemma closed (e : Dual D (triple a q t)) (i : Fin 3)
    (m : x∈field l (triple a q t)) : D i x∈field l (triple a q t) := by
  apply SigmaSharp.preserve (le_acl _) _ m (mem_acl.mp m)
  intro y hy
  apply SigmaSharp.adjoin_values (le_acl _) _ hy
  rintro _ ⟨j,rfl⟩
  rw [e i j]
  split
  · exact one_mem _
  exact zero_mem _

#print axioms dual_exists
#print axioms closed
end
end SigmaJac3
