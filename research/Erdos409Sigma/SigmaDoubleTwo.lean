import SigmaDoubleCutoff

/-! Two consecutive prime transitions cannot have broad generic starts and two near-minimal cofactors. -/

namespace SigmaDouble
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
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}

theorem two_steps {A Q : ℕ → ℕ → ℕ}
    (s : ∀ᶠ i in u,SigmaSieve.Chain (N i) 2 (A i) (Q i))
    (d : Broad u N (input (atIndex A 0) (atIndex Q 0)))
    (g : Generic l k (pair u (atIndex A 0) (atIndex Q 0)))
    (ma : boundedHeight l (rate N) (variableAt u (atIndex A 0)))
    (mb : boundedHeight l (rate N) (variableAt u (atIndex A 1))) : False := by
  obtain ⟨P,R,ax,_,B,e,X,Y,tx,ty,hx,hy,w⟩ := SigmaTables.forced s d g ma mb
  have h : ∀ᶠ i in u,Step (N i) (atIndex Q 0 i) (atIndex A 0 i)
      (atIndex Q 1 i) (atIndex A 1 i) := s.mono fun _ t => SigmaTables.step t
  have f : AlgebraicIndependent (lookup l plain) (pair u (atIndex A 0) (atIndex Q 0)) := by
    apply g
    refine ⟨fun _ => {()},?_,by simp [plain]⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using hn
  refine w (cutoff h d f ma mb ax ?_ tx ty hx hy)
  rcases e with rfl|rfl
  · exact (rate_top l).eventually (eventually_ge_atTop 0)
  filter_upwards [h] with i t
  exact Real.log_nonneg (by exact_mod_cast t.src.qp.pos)

#print axioms two_steps
end
end SigmaDouble
