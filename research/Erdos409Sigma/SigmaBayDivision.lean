import SigmaBayReturns

/-! Taking the integer quotient by a positive subpower number preserves the algebraic line. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaFoam (Start Trace)
open SigmaOrbit (boundedHeight)
open SigmaGale (AtMost)
open SigmaDune (Seed)
open SigmaDenominators (nat_mem)
open Polynomial
open Real (log)
variable {J : ℕ → ℤ[X]} {C : ℕ → ℤ}
open SigmaTables (constants constantField)
open SigmaGenericPair (variableAt)
open SigmaFoam (path_small family_int)
variable {D q r : ℕ → ℕ} {F : ℕ → ℚ[X]}
open SigmaFoam (up up_eval path)
open SigmaDenominators (regular mem_regular)

lemma division (l : Tendsto V u atTop) (h : N u q∈SigmaDune.base l a)
    (d : Dash u V D) (p : ∀ i,0< D i) :
    N u (fun i => q i/D i)∈SigmaDune.base l a := by
  have t {b : ℕ → ℕ} (e : Dash u V b) : N u b∈SigmaDune.base l a :=
    SigmaQuota.lower (constantField l) (variableAt u a)
      (SigmaTableFactor.constant l ⟨e.small l,1,by simpa using e 1⟩)
  have w := d.mono (b:=fun i => q i%D i) (.of_forall fun i => (Nat.mod_lt _ (p i)).le)
  have eq : N u q=N u D*N u (fun i => q i/D i)+N u (fun i => q i%D i) := by
    rw [←N_mul,←N_add]
    exact N_eq (.of_forall fun i => (Nat.div_add_mod _ _).symm)
  have c := div_mem (sub_mem h (t w)) (t d)
  have nz : N u D≠0 := mk_ne_zero.mpr (.of_forall fun i => Nat.cast_ne_zero.mpr (p i).ne')
  rw [eq,add_sub_cancel_right,mul_div_cancel_left₀ _ nz] at c
  exact c

def InBand (V H K q : ℕ → ℕ) (x p : ℕ → ℕ) (i : ℕ) :=
  V i< q i ∧ q i≤ H i^(K i+16) ∧ q i∣x (p i)

#print axioms division
#print axioms InBand
end
end SigmaBay
