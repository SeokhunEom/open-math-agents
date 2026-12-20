import SigmaFoamFamily

/-! Integral product and rough specialization force all three prime polynomials to have integral coefficients. -/

namespace SigmaFoam
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaGale (Axis AtMost evaluates)
open SigmaDenominators (regular mem_regular nat_mem)
open SigmaHeavy (Rough)
open SigmaIntegralPaths (Whole Models)
open Polynomial
variable {u : Ultrafilter ℕ} {V a q r x b m y z : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)}
variable {f : Polynomial (constantField l)} {W : U u} {k n d : ℕ}
variable {F G H : ℕ → ℚ[X]} {J : ℕ → ℤ[X]}

lemma rough_part {X Y V : ℕ} (w : Rough V X) (h : Y∣X) : Rough V Y :=
  fun _ v e => w _ v (dvd_trans e h)

lemma factors {F G H : ℚ[X]} {L t b q r : ℕ}
    (p : Whole (F*(G*H)^2)) (w : Rough L (b*(q*r)^2))
    (a₀ : eval (t:ℚ) F=b) (q₀ : eval (t:ℚ) G=q) (r₀ : eval (t:ℚ) H=r)
    (m : ∀ j,(F.coeff j).den≤ L) (n : ∀ j,(G.coeff j).den≤ L)
    (o : ∀ j,(H.coeff j).den≤ L) : Whole F ∧ Whole G ∧ Whole H := by
  refine ⟨SigmaTide.whole (x:=t) (y:=(q*r)^2) p (by rw [eval_pow,eval_mul,q₀,r₀];push_cast;rfl)
    (rough_part w (dvd_mul_left ..)) m,?_,?_⟩
  · apply SigmaTide.whole (x:=t) (y:=b*r*(q*r)) (g:=F*H*(G*H)) _ _ _ n
    · rw [show G*(F*H*(G*H))=F*(G*H)^2 by ring];exact p
    · simp only [eval_mul,a₀,q₀,r₀,Nat.cast_mul]
    exact rough_part w ⟨q,by ring⟩
  apply SigmaTide.whole (x:=t) (y:=b*q*(q*r)) (g:=F*G*(G*H)) _ _ _ o
  · rw [show H*(F*G*(G*H))=F*(G*H)^2 by ring];exact p
  · simp only [eval_mul,a₀,q₀,r₀,Nat.cast_mul]
  exact rough_part w ⟨r,by ring⟩

#print axioms rough_part
#print axioms factors
end
end SigmaFoam
