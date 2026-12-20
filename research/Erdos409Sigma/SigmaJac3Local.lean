import SigmaJac3Context

/-! The rational charts earn the stated amount in every eligible band. -/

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


lemma Context.third : ∀ᶠ i in u,0<t i ∧ t i≤N i^2 := by
  rcases h.cases with e|e
  · rw [e]
    exact h.step.mono fun _ s => ⟨s.dst.qp.pos,s.dst.base⟩
  rw [e]
  exact h.later.mono fun _ s => ⟨s.dst.qp.pos,s.dst.base⟩

lemma Context.small : ∀ᶠ i in u,∀ j,triple a q t i j<N i^6 := by
  filter_upwards [h.step,h.third,l.eventually (eventually_gt_atTop 1)] with i s m p
  intro j
  fin_cases j
  · exact s.src.other.trans_lt (Nat.pow_lt_pow_right p (by decide))
  · exact s.src.base.trans_lt (Nat.pow_lt_pow_right p (by decide))
  exact m.2.trans_lt (Nat.pow_lt_pow_right p (by decide))

lemma Context.local_est (p : ∀ j,X j≠0) (y : Y≠0) (k K : ℕ) :
    Works u N (triple a q t) (table a q t b c z X) (data q r z Y)
      (loadAt a q t r z X Y) k K := by
  filter_upwards [h.step,h.later,h.mod3,h.third,away y,
    eventually_all.mpr (fun j => away (p j))] with i s f m t₀ ny nx
  intro M v w pw
  have pm := Nat.zero_lt_of_lt v.pos
  have g : Valid M (a i) (q i) (t i) w (b i) (r i) (c i) (z i)
      (fun j => (X j).rep i) (Y.rep i) :=
    ⟨pm,s.src.ap.pos,s.src.qp.pos,t₀.1,pw,s.dst.ap.pos,s.dst.qp.pos,f.dst.ap.pos,f.dst.qp.pos,
      s.dst.qp.coprime_iff_not_dvd.mpr (fun d =>
        (v.upper.trans_lt s.dst.lq).not_ge (Nat.le_of_dvd pm d)),
      s.unit_b.2.symm,f.dst.qp.coprime_iff_not_dvd.mpr (fun d =>
        (v.upper.trans_lt f.dst.lq).not_ge (Nat.le_of_dvd pm d)),
      SigmaThreeMin.disjoint f.dst.qp m _,f.unit_b.2.symm,nx,ny⟩
  exact g.good

#print axioms Context.third
#print axioms Context.small
#print axioms Context.local_est
end
end SigmaJac3
