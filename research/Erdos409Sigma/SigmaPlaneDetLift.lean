import SigmaPlaneDetLabels

/-! Lift every row of one packet to two-variable polynomials modulo any fixed prime power. -/

namespace SigmaPlaneDet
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open Matrix
open SigmaCertificates (Constraint survive)
open SigmaCertificates (Good Chart key Survives args floorP base integral height_bound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ → ι → ℕ} {v : ℕ → K}

omit [Fintype ι] [DecidableEq ι] in
lemma lift_all {Q : Family 2} {a q x : ι → ℕ} (b : ι) (h : m.Prime)
    (k : ∀ i,Good Q m (a i) (q i) (x i))
    (f : ∀ i,a i%m=a b%m) (g : ∀ i,q i%m=q b%m)
    (r : ∀ i,x i%m=x b%m) (t : ℕ) :
    ∃ P : Param 2,∀ i,MvPolynomial.eval ![(a i:ℤ),(q i:ℤ)] P ≡ (x i:ℤ) [ZMOD (m:ℤ)^t] := by
  let _ : Fact m.Prime := ⟨h⟩
  let c : Fin 2 → ZMod m := ![(a b:ZMod m),(q b:ZMod m)]
  have d (i : ι) : ∀ j,(![(a i:ℤ),(q i:ℤ)] j:ZMod m)=c j := by
    intro j
    fin_cases j
    · simpa [c] using SigmaLabels.cast_equal (f i)
    simpa [c] using SigmaLabels.cast_equal (g i)
  have e (i : ι) : ((x i:ℤ):ZMod m)=(x b:ZMod m) := by
    simpa using SigmaLabels.cast_equal (r i)
  have j : (residue Q c).derivative.eval (x b:ZMod m)≠0 := by
    rw [←(reduce_pair Q (d b) (e b)).2,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun p => (k b).2 (by simpa using Int.natAbs_dvd_natAbs.mpr p)
  obtain ⟨P,l⟩ := SigmaLinear.lift Q c (x b:ZMod m) j t
  refine ⟨P,fun i => ?_⟩
  exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ (Nat.le_succ _)).trans
    (l _ _ (d i) (e i) (k i).1))).symm

#print axioms lift_all
end
end SigmaPlaneDet
