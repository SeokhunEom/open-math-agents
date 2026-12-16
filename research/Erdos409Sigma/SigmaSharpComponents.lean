import SigmaSharpJacobian

/-! Separate numerator and denominator bounds. The numerator gains the entire level N. -/

namespace SigmaSharp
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
open SigmaDouble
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
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)

lemma signed (z : ℚ) (nz : z≠0) :
    log (z.num.natAbs:ℝ) = den z + log (z:ℝ) := by
  have p := Rat.num_ne_zero.mpr nz
  have d := z.den_pos
  rw [Rat.cast_def,Real.log_div (by exact_mod_cast p) (by positivity),
    Nat.cast_natAbs,Int.cast_abs,Real.log_abs,den_eq,SigmaDenominators.cost]
  ring

theorem components
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (d : Broad u N (input a q)) (g : AlgebraicIndependent (lookup l plain) (pair u a q))
    (ax : SigmaTables.axes P Q (pair u a q))
    (tx : IsAlgebraic (Surface l (pair u a q)) X)
    (ty : IsAlgebraic (Surface l (pair u a q)) Y)
    (hx : X∈regular l) (hy : Y∈regular l)
    (eq : W=SigmaTables.jac P Q (variableAt u r) X Y) (nw : W≠0) :
    Tiny u (rate N) (fun i => log (W.rep i).den+rate N i+rate r i-rate a i-rate q i) ∧
    Tiny u (rate N) (fun i => log (W.rep i).num.natAbs+rate N i-
      log (X.rep i:ℝ)-log (Y.rep i:ℝ)) := by
  have s := sharp h d g ax tx ty hx hy eq nw
  have t := s.add (Tiny.mul (rate_top l) ((negligible hx).add (negligible hy))
    (by norm_num : (0:ℝ) ≤ 2))
  constructor
  · apply t.mono
    filter_upwards with i
    have m := le_max_left (log (r i)-log (a i)-log (q i))
      (log (W.rep i:ℝ)-log (X.rep i:ℝ)-log (Y.rep i:ℝ))
    have v := den_eq (W.rep i)
    unfold SigmaDenominators.cost at v
    unfold price rate
    linarith only [m,v]
  apply t.mono
  filter_upwards [mk_ne_zero.mp (show liftQ u W.rep≠0 by rwa [mk_rep])] with i hi
  have m := le_max_right (log (r i)-log (a i)-log (q i))
    (log (W.rep i:ℝ)-log (X.rep i:ℝ)-log (Y.rep i:ℝ))
  rw [signed _ hi]
  unfold price
  linarith only [m]

#print axioms components
end
end SigmaSharp
