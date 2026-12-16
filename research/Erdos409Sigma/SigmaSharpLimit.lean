import SigmaSharpTransfer

/-! The relative Jacobian inequality excludes a positive income on sufficiently many independent rows. -/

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
open ArithmeticJacobian SigmaSum
open SigmaUltralog (Z)
open SigmaSaving (rat)
variable {u : Ultrafilter ℕ} {F A I J : Type} [Field F] [Fintype A] [Fintype I]
variable {M N : ℕ → ℕ} {a q w b r : ℕ → I → ℕ} {s : ℕ → A → ℕ}
variable {x y z : ℕ → I → ℚ} {H : ℕ → ℝ} {l : Tendsto N u atTop}
open SigmaDouble

theorem bound_income (e : Rows u M s a q w b r x y z)
    (m : Tendsto H u atTop) (sm : ∀ j,source u s a q j ∈ small m)
    (d : Columns A I → Derivation ℚ (U u) (U u))
    (f : Frame (Z u s) (variableAt u M) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r)
      (lift u x) (lift u y) (lift u z) d)
    (h : ∀ i,Z u w i ∈ Hull (source u s a q) ∧
      Z u b i*(Z u r i)^2 ∈ Hull (source u s a q) ∧
      lift u x i ∈ Hull (source u s a q) ∧ lift u y i ∈ Hull (source u s a q))
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in u,balance M s a q r x y z n ≤ charge ℚ ℚ + ε*H n := by
  let R := menu (Z u s) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r) (lift u x) (lift u y)
  have n (t) : ordinary d (R t) ≠ 0 := by
    apply logged.mp
    unfold R
    rw [f.formula]
    exact e.dne t
  let : Nonempty (I → Mode) := ⟨fun _ => .raw⟩
  have k := f.coordinates.budget m sm (in_menu _ _ _ _ _ _ _ _ h) n
  simp only [f.formula] at k
  exact apply_income e k he

lemma exceeds {ε B : ℝ}
    (t : Tendsto H u atTop) (j : B+1 ≤ Fintype.card I * ε)
    (p : ∀ᶠ n in u,expense (s n) ≤ B*H n)
    (h : ∀ᶠ n in u,∀ i,ε*H n ≤ income (M n) (a n i) (q n i) (r n i) (x n i) (y n i) (z n i))
    (c : ∀ᶠ n in u,balance M s a q r x y z n ≤ charge ℚ ℚ + 1/2*H n) : False := by
  obtain ⟨n,e,v,o,d,b⟩ := (p.and (h.and (c.and ((t.eventually (eventually_ge_atTop 0)).and
    (t.eventually (eventually_gt_atTop (2*charge ℚ ℚ))))))).exists
  have l := sum_le_sum (s:=univ) fun i _ => v i
  rw [sum_const,card_univ,nsmul_eq_mul] at l
  unfold balance at o
  linarith only [mul_le_mul_of_nonneg_right j d,l,o,e,b]

theorem contradict_income {E : Type} [Field E] [CharZero E] {T : Set E} {P Q : Derivation ℚ E E}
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
    (h : ∀ᶠ n in u,∀ i,ε*H n ≤ income (M n) (a n i) (q n i) (r n i) (x n i) (y n i) (z n i)) :
    False := by
  obtain ⟨d,c⟩ := coordinates ai
  have frm := make_frame c ln g p t eq n ex ey er ez
  apply exceeds m j pr h
  apply bound_income e m sm d frm _ (by norm_num : (0:ℝ)<1/2)
  intro i
  rw [ex,ey]
  exact ⟨(ln.member i).1,(ln.member i).2,(g i).mem p,(g i).mem t⟩

#print axioms bound_income
#print axioms contradict_income
end
end SigmaSharp
