import SigmaHarborMixed

/-! A single field captures every fixed split in the mixed chain starting from an admitted value. -/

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

def Chain (u : Ultrafilter ℕ) (M : ℕ → ℕ) (w : ℕ) (X A Q R Y B : ℕ → ℕ → ℕ) :=
  ∀ i,∀ᶠ j in u,Mixed w (M j) (X i j) (A i j) (Q i j) (R i j) (Y i j) (B i j) ∧
    X (i+1) j=B i j*Y i j^2

def Covers (u : Ultrafilter ℕ) (E : IntermediateField ℚ (U u)) (X A Q R : ℕ → ℕ → ℕ) :=
  ∀ i,N u (X i)∈E ∧ N u (A i)∈E ∧ N u (Q i)∈E ∧ N u (R i)∈E

lemma Closed.covers (h : Closed l E) (g : Chain u M w X A Q R Y B₀) (t : N u (X 0)∈E) :
    Covers u E X A Q R := by
  have p (i : ℕ) (v : N u (X i)∈E) := h.mixed (x:=X i) (a:=A i) (q:=Q i)
    (r:=R i) (y:=Y i) (b:=B₀ i) (w:=w) ((g i).mono fun _ e => e.1) v
  have v (i : ℕ) : N u (X i)∈E := by
    induction i with
    | zero => exact t
    | succ i ih =>
      rw [N_eq ((g i).mono fun _ e => e.2),SigmaRank.eval_state]
      exact (p i ih).2.2.2
  intro i
  obtain ⟨a,q,r,_⟩ := p i (v i)
  exact ⟨v i,a,q,r⟩

#print axioms Chain
#print axioms Covers
#print axioms Closed.covers
end
end SigmaHarbor
