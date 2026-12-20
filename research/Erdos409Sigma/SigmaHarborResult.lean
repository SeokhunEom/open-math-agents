import SigmaHarborChain
import SigmaHarborFinite

/-! One short label and finitely many actual factors recover every fixed transition in any mixed chain. -/

namespace SigmaHarbor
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
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {f : I → U u} {p : I → ℝ}
variable {C B : ℝ} {S : Set (U u)}
open SigmaLookup (Short lookup)
open SigmaTri (cl)
variable {L : ℕ → ℕ} {T : Set (U u)} {m : ℕ} {d : I → U u} {h : I → ℝ}
variable {A Q R X Y B₀ : ℕ → ℕ → ℕ}

def factors (u : Ultrafilter ℕ) (A Q R : ℕ → ℕ → ℕ) :=
  Set.range (N u ∘ A) ∪ Set.range (N u ∘ Q) ∪ Set.range (N u ∘ R)

theorem recover (l : Tendsto M u atTop) (b : ∀ᶠ j in u,0< X 0 j ∧ X 0 j≤ M j^n)
    (g : Chain u M w X A Q R Y B₀) (m : ℕ) :
    ∃ (T : Set (U u)) (L : ℕ → ℕ),T.Finite ∧ T⊆factors u A Q R ∧ Short (m+1) u M L ∧ Covers u
      (cl (insert (N u (X 0)) ((lookup l L : Set (U u)) ∪ T))) X A Q R := by
  obtain ⟨E,e,_,_,h,d⟩ := seed l b
  have v := h.covers g e
  have a : factors u A Q R⊆(E : Set (U u)) := by
    rintro _ ((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
    · exact (v i).2.1
    · exact (v i).2.2.1
    exact (v i).2.2.2
  obtain ⟨T,L,f,w,k,p⟩ := d.finite a m
  let F := cl (insert (N u (X 0)) ((lookup l L : Set (U u)) ∪ T))
  refine ⟨T,L,f,w,k,fun i => ?_⟩
  have ca : N u (A i)∈F := p (.inl (.inl ⟨i,rfl⟩))
  have cq : N u (Q i)∈F := p (.inl (.inr ⟨i,rfl⟩))
  have cr : N u (R i)∈F := p (.inr ⟨i,rfl⟩)
  refine ⟨?_,ca,cq,cr⟩
  rw [N_eq ((g i).mono fun _ e => e.1.1)]
  simp only [sq,N_mul]
  exact mul_mem ca (mul_mem (mul_mem cq cr) (mul_mem cq cr))

#print axioms factors
#print axioms recover
end
end SigmaHarbor
