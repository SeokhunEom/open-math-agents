import SigmaJac3Bracket

/-! The ternary bracket saves one power of the common scale. -/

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


theorem Context.scale (m : ok l a q t x) (n : ok l a q t y) (d : ok l a q t w)
    (sx : Scale u N α x) (sy : Scale u N β y) (sw : Scale u N γ w)
    (p : 0≤α+β+γ-1) : Scale u N (α+β+γ-1) (bracket r z D x y w) := by
  by_cases f : bracket r z D x y w=0
  · rw [f];exact Scale.zero p
  intro b' s
  let δ := (b'-(α+β+γ-1))/4
  have k : 0<δ := by dsimp [δ];linarith
  filter_upwards [h.test m n d rfl f _ k,sx (α+δ) (by linarith),
    sy (β+δ) (by linarith),sw (γ+δ) (by linarith)] with i e i₁ i₂ i₃
  have v : log ((bracket r z D x y w).rep i:ℝ) -
      (log (x.rep i:ℝ)+log (y.rep i:ℝ)+log (w.rep i:ℝ)) ≤
      testAt a q t r z ![x,y,w] (bracket r z D x y w) i := by
    unfold testAt SigmaLocal3.score
    apply le_trans _ (le_max_right ..)
    simp [Fin.sum_univ_three]
  dsimp [δ] at e i₁ i₂ i₃
  linarith only [e,i₁,i₂,i₃,v]

#print axioms Context.scale
end
end SigmaJac3
