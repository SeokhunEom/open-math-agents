import SigmaInclineSlope

/-! Sum of relative slope heights along a triangular family of prime triples. -/

namespace SigmaIncline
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
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}
variable {I A J : Type} [Fintype I] [Fintype A]
variable {z : A → U u} {x : I → U u} {f g : I → J → U u}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)}
variable [LinearOrder I]
variable {R B : I → U u}
variable {Q W C : I → ℕ → ℕ}

theorem slope_bound (l : Tendsto H u atTop)
    (ax : Coordinates (Sum.elim z x) D)
    (q : ∀ j,Sum.elim z x j ∈ small l)
    (h : Layer z x R B)
    (e : ∀ i,x i=N u (Q i)) (w : ∀ i,R i=N u (W i)) (b : ∀ i,B i=N u (C i))
    (p : ∀ i,∀ᶠ n in u,Split (Q i n) (W i n) (C i n))
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n in u,(∑ i,height ((slope D x R i).rep n)) ≤
      (∑ j,SigmaUltralog.cost ((z j).rep n)) + charge ℚ ℚ + ε*H n := by
  let F := fun i => point (x i) (R i) (B i) (slope D x R i)
  let G := fun i => ratio (slope D x R i)
  have nx (i : I) : x i ≠ 0 := ax.ai.ne_zero (.inr i)
  have fn (i j) : F i j≠0 := pnz (nx i) (h.rne i) (h.bne i) j
  have fm (i j) : F i j∈Hull (Sum.elim z x) :=
    inner (axis (Sum.elim z x) (.inr i)) (h.hull i) (nx i) (h.rne i)
      (SigmaCargo.included h.known i) _ j
  have earn (i : I) : ∀ᶠ n in u,Admits (F i) (G i) n (height ((slope D x R i).rep n)) := by
    dsimp only [F,G]
    rw [e i,w i,b i]
    exact earned _ (p i)
  have budget := estimate (g:=G) l ax q fm fn (fun _ j => rnz _ j) (h.along ax) ep
  filter_upwards [budget,eventually_all.mpr earn] with n a t
  linarith only [a _ t]

#print axioms slope_bound
end
end SigmaIncline
