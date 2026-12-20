import SigmaJac3Bracket

/-! The raw basis determinant forces the product of the prime bases down to the boundary. -/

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


variable (h : Context a q t b r c z D)
lemma oa : ok l a q t (variableAt u a) :=
  ⟨(initial l a q t).1,nat_mem l _⟩
lemma oq : ok l a q t (variableAt u q) :=
  ⟨(initial l a q t).2.1,nat_mem l _⟩
lemma ot : ok l a q t (variableAt u t) :=
  ⟨(initial l a q t).2.2,nat_mem l _⟩
include h
lemma Context.ob : ok l a q t (variableAt u b) := ⟨h.mb,nat_mem l _⟩
lemma Context.or' : ok l a q t (variableAt u r) := ⟨h.mr,nat_mem l _⟩

lemma Context.balance :
    Tiny u (rate N) (fun i => before a q t r z i + rate N i) := by
  have e : vol u r z=bracket r z D (variableAt u a) (variableAt u q) (variableAt u t) := by
    rw [bracket,jac,h.first,h.da,ite_eq_left rfl,mul_one]
  have t₀ := h.test oa oq ot e h.nv
  intro ε p
  filter_upwards [t₀ ε p] with i w
  exact (add_le_add_left (le_max_left _ _) _).trans w

#print axioms oa
#print axioms oq
#print axioms ot
#print axioms Context.ob
#print axioms Context.or'
#print axioms Context.balance
end
end SigmaJac3
