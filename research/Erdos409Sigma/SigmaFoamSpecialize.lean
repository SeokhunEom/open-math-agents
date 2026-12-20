import SigmaFoamInteger

/-! Extract integer polynomial factors with the correct specializations and the correct multiplicities. -/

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
open SigmaSail (Row Possible)
open SigmaTide (input output part geom Safe Actual step)
variable {A B D : ℕ → ℤ[X]} {c : ℕ → ℕ}
variable {I J₀ U₀ Q R : ℤ[X]} {L t n₀ c₀ b₀ q₀ r₀ y₀ z₀ : ℕ}

structure Match (I : ℤ[X]) (t b q r : ℕ) (B Q R : ℤ[X]) : Prop where
  poly : input B Q R=I
  first : eval (t:ℤ) B=(b:ℤ)
  mid : eval (t:ℤ) Q=(q:ℤ)
  last : eval (t:ℤ) R=(r:ℤ)
  one : R=1 ↔ r=1
  double : Q=R ↔ q=r

lemma specialize {F G H : ℚ[X]} (p : up I=F*(G*H)^2) (w : Rough L (b₀*(q₀*r₀)^2))
    (h : eval (t:ℚ) F=b₀) (v : eval (t:ℚ) G=q₀) (e : eval (t:ℚ) H=r₀)
    (m : ∀ j,(F.coeff j).den≤ L) (n : ∀ j,(G.coeff j).den≤ L)
    (o : ∀ j,(H.coeff j).den≤ L) (a₁ : H=1 ↔ r₀=1) (a₂ : G=H ↔ q₀=r₀) :
    ∃ B Q R,Match I t b₀ q₀ r₀ B Q R := by
  obtain ⟨⟨B,rfl⟩,⟨Q,rfl⟩,⟨R,rfl⟩⟩ := factors ⟨I,p⟩ w h v e m n o
  refine ⟨B,Q,R,?_,up_eval.mp h,up_eval.mp v,up_eval.mp e,?_,?_⟩
  · apply up_inj
    rw [p,input,up,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_mul]
  · have d : up R=up 1 ↔ r₀=1 := by simpa [up] using a₁
    exact up_inj.eq_iff.symm.trans d
  exact up_inj.eq_iff.symm.trans a₂

#print axioms Match
#print axioms specialize
end
end SigmaFoam
