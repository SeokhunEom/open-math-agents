import SigmaTripleStepFixed

/-! A dependent triple over an independent pair gives algebraicity of the last base. -/

namespace SigmaTripleStep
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
open SigmaTables (atIndex record)
open SigmaSieve (Chain)
open SigmaCofactor (shift start forward)
open SigmaJac3 (triple Context bracket ok ahead)
variable {A R : ℕ → ℕ → ℕ} {m j : ℕ}


open SigmaGenericPair (pair)
open SigmaSharp (belongs)


lemma dependent (g : AlgebraicIndependent (constants l) (pair u a q)) (h : ¬Free l a q r) :
    variableAt u r∈belongs l a q := by
  rw [belongs,mem_acl]
  by_contra n
  have v : AlgebraicIndependent (constants l)
      (Sum.elim (pair u a q) (fun _ : Unit => variableAt u r)) :=
    ai_sum_iff.mpr ⟨g,algebraicIndependent_unique_type_iff.mpr n⟩
  apply h
  unfold Free
  let f : Fin 3 → Bool ⊕ Unit := ![.inl true,.inl false,.inr ()]
  convert! v.comp f (by unfold f;decide : Function.Injective f) using 1
  funext j
  fin_cases j <;> rfl

lemma base_full (g : AlgebraicIndependent (constants l) (pair u a q))
    (s : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)) :
    AlgebraicIndependent (lookup l plain) (pair u a q) := by
  apply SigmaTables.arbitrary g
  intro i
  cases i
  · exact SigmaDouble.nat_small l (s.mono fun _ e => e.src.base)
  exact SigmaDouble.nat_small l (s.mono fun _ e => e.src.other)

#print axioms dependent
#print axioms base_full
end
end SigmaTripleStep
