import SigmaPitchBalance

/-! An excess of mixed rows contradicts the determinant bound. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open SigmaLookup (rate rate_top)
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {V M : ℕ → ℕ} {k w m : ℕ}
variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A]
variable {s : ℕ → H → ℕ} {x a d y b : ℕ → I → ℕ} {j : I → Option ℚ}
variable {T : ℕ → ℝ} {D : H ⊕ I → Derivation ℚ (U u) (U u)}
variable {C : ℝ} {width : ℕ}
variable {s₀ : ℕ → A → ℕ} {r : ℕ → Fin m → ℕ}

theorem contradiction [LinearOrder I] (l₀ : Tendsto V u atTop)
    (gain : ∀ᶠ n in u,M n^(m*(width+1))≤ ∏ i,y n i)
    (big : 2*(C+1) ≤ m) (rel : ∀ᶠ n in u,V n ≤ M n^2)
    (sp : ∀ᶠ n in u,∀ j,0< s₀ n j) (rp : ∀ᶠ n in u,∀ j,0< r n j)
    (sm : ∀ᶠ n in u,log ((∏ j,s₀ n j:ℕ):ℝ) ≤ C*rate V n)
    (bnd : ∀ᶠ n in u,∀ j,r n j ≤ M n^width)
    (g : ∀ᶠ n in u,∀ i,Row width (M n) (x n i) (a n i) (d n i) (y n i) (b n i) (j i))
    (q : ∀ j,Sum.elim (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x) j ∈ small (rate_top l₀))
    {D : (A ⊕ Fin m) ⊕ I → Derivation ℚ (U u) (U u)}
    (ax : Coordinates (Sum.elim (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x)) D)
    (e : ∀ i,facts (u:=u) state j x a d i∈cl (prior (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x) i))
    (h : ∀ i,facts (u:=u) extra j x a d i∈cl (prior (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x) i)) :
    False := by
  have pos : ∀ᶠ n in u,∀ j,0< Sum.elim (s₀ n) (r n) j := by
    filter_upwards [sp,rp] with n s₁ r₁
    rintro (j|j)
    · exact s₁ j
    exact r₁ j
  have k := balance (rate_top l₀) (limit l₀ rel) ax q pos g e h
  suffices ∀ᶠ _ in (u : Filter ℕ),False from this.exists.choose_spec
  filter_upwards [k,rel,sp,rp,sm,bnd,gain,l₀.eventually (eventually_gt_atTop 0),
    (rate_top l₀).eventually (eventually_gt_atTop (2*charge ℚ ℚ))] with n kn t s₁ r₁ e f w h j
  have c : rate V n ≤ charge ℚ ℚ + 1/2*rate V n :=
    (excessive big h t s₁ r₁ e f w).trans kn
  linarith only [c,j]

#print axioms contradiction
end
end SigmaPitch
