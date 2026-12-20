import SigmaFourthRealize
import SigmaFourthBound

/-! A fixed positive excess contradicts the bound with enough fourth-power rows. -/

namespace SigmaFourth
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
open ArithmeticJacobian SigmaSum
open SigmaUltralog (Z)
open SigmaSaving (rat)
variable {u : Ultrafilter ℕ} {F A I J : Type} [Field F] [Fintype A] [Fintype I]
variable {M N : ℕ → ℕ} {a q w b r : ℕ → I → ℕ} {s : ℕ → A → ℕ}
variable {x y z : ℕ → I → ℚ} {H : ℕ → ℝ} {l : Tendsto N u atTop}

theorem impossible {E : Type} [Field E] [CharZero E] {T : Set E} {P Q : Derivation ℚ E E}
    {X Y Z R : E} {f : I → E →+* U u} {B C : U u} {ε O : ℝ}
    (e : Rows u M s a q w b r x y z)
    (m : Tendsto H u atTop) (sm : ∀ j,source u s a q j ∈ small m)
    (ai : AlgebraicIndependent ℚ (source u s a q))
    (ln : Lines (SigmaUltralog.Z u s) (variableAt u M) B C (SigmaUltralog.Z u a) (SigmaUltralog.Z u q) (SigmaUltralog.Z u w) (SigmaUltralog.Z u b) (SigmaUltralog.Z u r))
    (g : ∀ j,Match (SigmaUltralog.Z u s) (SigmaUltralog.Z u a j) (SigmaUltralog.Z u q j) (f j) T P Q)
    (p : X ∈ closureOf T) (t : Y ∈ closureOf T)
    (eq : Z=R*(P X*Q Y-Q X*P Y)) (n : R≠0)
    (ex : ∀ i,lift u x i=f i X) (ey : ∀ i,lift u y i=f i Y)
    (er : ∀ i,SigmaUltralog.Z u r i=f i R) (ez : ∀ i,lift u z i=f i Z)
    (j : O+1 ≤ Fintype.card I * ε)
    (pr : ∀ᶠ n in u,expense (s n) ≤ O*H n)
    (h : ∀ᶠ n in u,∀ i,ε*H n ≤ reward (M n) (a n i) (q n i) (r n i) (x n i) (y n i) (z n i)) :
    False := by
  obtain ⟨d,c⟩ := coordinates ai
  have frm := make_frame c ln g p t eq n ex ey er ez
  apply too_much m j pr h
  apply e.bound m sm d frm _ (by norm_num : (0:ℝ)<1/2)
  intro i
  rw [ex,ey]
  exact ⟨(ln.member i).1,(ln.member i).2,(g i).mem p,(g i).mem t⟩

#print axioms impossible
end
end SigmaFourth
