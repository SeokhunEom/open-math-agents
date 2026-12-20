import SigmaJac3Input

/-! The incoming derivative survives modulo the third base, excluding a fixed middle coordinate. -/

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
include h


lemma Context.oc (j : variableAt u z∈field l (triple a q t)) :
    ok l a q t (variableAt u c) := by
  refine ⟨?_,nat_mem l _⟩
  have w := div_mem h.last (pow_mem j 2)
  rwa [quad,mul_div_cancel_right₀ _ (pow_ne_zero 2 h.nz)] at w

theorem Context.residual (m : variableAt u z∈field l (triple a q t)) :
    bracket r z D (variableAt u z) (variableAt u q) (variableAt u t) /
      variableAt u z∉SigmaPlace.place u z := by
  intro e
  have s := h.admits (h.oc m) oq ot
  have p := h.later.mono fun _ i => i.dst.qp
  have k := SigmaBorder.enter l p (h.later.mono fun _ i => i.dst.lq.le) s
  apply SigmaPlace.no_inverse p
  have i : variableAt u z * (bracket r z D (variableAt u c) (variableAt u q) (variableAt u t)+
      2*variableAt u c*(bracket r z D (variableAt u z) (variableAt u q) (variableAt u t) /
      variableAt u z)) = phi (variableAt u q)*phi (variableAt u r) := by
    have j := h.dlast
    simp only [quad,Derivation.leibniz,sq,smul_eq_mul] at j
    rw [bracket,bracket,jac,jac,h.first,h.first,vol,
      ←(eq_div_iff (mul_ne_zero h.nr h.nr)).mp j]
    field_simp [h.nz]
    ring
  refine SigmaBorder.factor_unit i (mul_ne_zero (SigmaBorder.no_phi _) (SigmaBorder.no_phi _))
    (add_mem k (mul_mem (mul_mem (by simp : (2:U u)∈SigmaPlace.place u z)
      (SigmaPlace.nat_place u z c)) e)) ?_
  rw [mul_inv_rev]
  exact mul_mem (SigmaBorder.phi_coprime p h.mod3 r) (SigmaBorder.phi_coprime p h.mod3 q)

theorem Context.no_jump (e : t=z) : False := by
  have m := (initial l a q t).2.2
  apply h.residual (by simpa [e] using m)
  have f : D 0 (variableAt u z)=0 := by rw [←e];simp [h.dt]
  rw [bracket,jac,h.first,f,mul_zero,zero_div]
  exact zero_mem _

#print axioms Context.oc
#print axioms Context.residual
#print axioms Context.no_jump
end
end SigmaJac3
