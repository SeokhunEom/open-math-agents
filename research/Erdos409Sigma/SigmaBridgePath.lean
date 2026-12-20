import SigmaBridgeBound

/-! Encode consecutive fourth-power and square steps by three coordinates. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
open SigmaSaving (Params params data shift_back lift_affine)
open SigmaUltralog (N_add N_mul N_ne)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {M Q B : ℕ} {c : Fin 2 → ℕ}

structure Path where
  x : ℕ
  t : ℕ
  q : ℕ
  a : ℕ
  y : ℕ
  b : ℕ

def entry (p : Path) : Option (Fin 2) → ℕ
  | none => p.x
  | some j => ![p.t,p.q] j

structure Fit (M : ℕ) (p : Path) : Prop where
  next : Cell width M p.q p.a p.y p.b
  first : 0< p.x
  root : 0< p.t
  capx : p.x^4≤ M^5
  capt : p.t^4≤ M^5
  eq : p.a*p.q^2+1=(p.x+1)*SigmaFourth.geom p.t

variable {p : Path} (v : Fit M p)
include v

lemma Fit.mp : 0< M := lt_of_lt_of_le (by decide) v.next.level

lemma Fit.xle : p.x≤ M^2 :=
  le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Nat.zero_le (M^2))
    (v.capx.trans (by rw [←pow_mul];exact Nat.pow_le_pow_right v.mp (by decide)))

lemma Fit.tle : p.t≤ M^2 :=
  le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (Nat.zero_le (M^2))
    (v.capt.trans (by rw [←pow_mul];exact Nat.pow_le_pow_right v.mp (by decide)))

omit v in
lemma Fit.slope : 0< SigmaFourth.geom p.t := by unfold SigmaFourth.geom;positivity

lemma Fit.cop : p.q.Coprime (SigmaFourth.geom p.t) := by
  apply v.next.px.coprime_iff_not_dvd.mpr
  intro d
  have t : p.q ∣ p.a*p.q^2 + 1 := v.eq.symm ▸ dvd_mul_of_dvd_right d (p.x+1)
  have l : p.q ∣ p.a*p.q^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  exact v.next.px.not_dvd_one ((Nat.dvd_add_right l).mp t)

#print axioms Fit.mp
#print axioms Fit.xle
#print axioms Fit.tle
#print axioms Fit.slope
#print axioms Fit.cop
end
end SigmaBridge
