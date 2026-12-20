import SigmaJac3Local
import SigmaJac3Inside
import SigmaJac3Change

/-! Obtain two cheap coprime moduli arbitrarily close to the full scale. -/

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


lemma live (e : Y=jac r z D X) (n : Y≠0) : ∀ j,X j≠0 := by
  intro j h
  apply n
  rw [e,jac,cube,Matrix.det_eq_zero_of_column_eq_zero j,mul_zero]
  intro i
  simp [h]

variable (h : Context a q t b r c z D)
include h


lemma Context.select (m : ∀ j,X j∈field l (triple a q t))
    (e : Y=jac r z D X) (n : Y≠0) (p : 0<ε) (k : ℕ) :
    ∃ K,∀ᶠ i in u,∃ M,Band (N i) k K M ∧ loadAt a q t r z X Y i M≤ε*rate N i := by
  have v : ∃ K,Rule k K := SigmaSieveHash.affine_selection (0:Fin 3) (by decide) 6 k
  obtain ⟨K,w⟩ := v
  exact ⟨K,SigmaVolume3.affordable h.dual (h.inside m) (h.det e)
    (h.step.mono fun _ s => s.src.ap.pos) h.small h.many h.free w
    (h.local_est (live e n) n _ _) p⟩

lemma Context.bands (m : ∀ j,X j∈field l (triple a q t))
    (e : Y=jac r z D X) (n : Y≠0) (p : 0<ε) :
    ∀ᶠ i in u,∃ M T : ℕ,M.Coprime T ∧
      rate N i≤log M+ε*rate N i ∧ rate N i≤log T+ε*rate N i ∧
      loadAt a q t r z X Y i M≤ε*rate N i ∧ loadAt a q t r z X Y i T≤ε*rate N i := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have first : 1≤(k:ℝ)*ε := ((div_lt_iff₀ p).mp hk).le
  obtain ⟨K,t₀⟩ := h.select m e n p k
  let j := K+3+k
  have second : 1≤(j:ℝ)*ε :=
    first.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ j by dsimp [j];omega)) p.le)
  obtain ⟨R,s⟩ := h.select m e n p j
  filter_upwards [t₀,s] with i a₁ b₁
  obtain ⟨M,v,f⟩ := a₁
  obtain ⟨T,w,g⟩ := b₁
  exact ⟨M,T,v.disjoint w (by unfold j;omega),v.close first,w.close second,f,g⟩

#print axioms live
#print axioms Context.select
#print axioms Context.bands
end
end SigmaJac3
