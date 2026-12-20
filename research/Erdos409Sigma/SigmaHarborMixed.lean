import SigmaHarborSeed

/-! At any fixed index either type of prime transition may occur, with the type allowed to vary with the sample. -/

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

def Mixed (w M x a q r y b : ℕ) :=
  x=a*(q*r)^2 ∧
  ((r=1 ∧ SigmaCargo.Cell w M q a 1 y b) ∨
    (SigmaQuota.Cell M a q r y b ∧ Pair w M q a r y b))

lemma Closed.mixed (h : Closed l E)
    (g : ∀ᶠ i in u,Mixed w (M i) (x i) (a i) (q i) (r i) (y i) (b i))
    (t : N u x∈E) :
    N u a∈E ∧ N u q∈E ∧ N u r∈E ∧ N u b*N u y^2∈E := by
  have e : normal u q a r∈E := by
    have k := N_eq (g.mono fun _ p => p.1)
    rw [k] at t
    simpa only [normal,sq,N_mul] using t
  by_cases z : ∀ᶠ i in u,r i=1 ∧ SigmaCargo.Cell w (M i) (q i) (a i) 1 (y i) (b i)
  · have m : N u r=1 := (N_eq (S:=fun _ => 1) (z.mono fun _ k => k.1)).trans (one _)
    rw [normal,m,mul_one] at e
    obtain ⟨g,v,p⟩ := h.first (c:=fun _ => 1) (y:=y) (b:=b) (w:=w)
      (z.mono fun _ k => k.2) e (by rw [one];exact one_mem _)
    exact ⟨v,g,by rw [m];exact one_mem _,p⟩
  have j := (g.and (Ultrafilter.eventually_not.mpr z)).mono fun _ b => b.1.2.resolve_left b.2
  exact h.triple (w:=w) (j.mono fun _ p => p.1) (j.mono fun _ p => p.2) e

#print axioms Mixed
#print axioms Closed.mixed
end
end SigmaHarbor
