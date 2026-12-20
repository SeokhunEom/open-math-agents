import SigmaFoamFactors

/-! Integral specializations and the agreement test preserve equality and equality to one. -/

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

abbrev up (P : ℤ[X]) := P.map (Int.castRingHom ℚ)

lemma up_inj : Function.Injective up := Polynomial.map_injective _ Int.cast_injective

lemma up_eval {J : ℤ[X]} {m a : ℕ} :
    eval (a:ℚ) (up J)=(m:ℚ) ↔ eval (a:ℤ) J=(m:ℤ) := by
  have h := eval_map_apply (p:=J) (Int.castRingHom ℚ) (a:ℤ)
  simp only [Int.coe_castRingHom,Int.cast_natCast] at h
  rw [up,h,←Int.cast_natCast m,Int.cast_inj]

lemma Family.iff_eq (s : Seed l a) (e : Family u V a x F) (w : Family u V a y G) :
    ∀ᶠ i in u,F i=G i ↔ x i=y i := by
  by_cases b : x =ᶠ[u] y
  · filter_upwards [e.agree s w b,b] with i h q
    exact iff_of_true h q
  filter_upwards [Ultrafilter.eventually_not.mpr b,e.point,w.point] with i j p q
  have m : F i≠G i := fun r => j (Nat.cast_injective (p.symm.trans (by rw [r,q])))
  exact iff_of_false m j

lemma Family.iff_one (s : Seed l a) (e : Family u V a x F) :
    ∀ᶠ i in u,F i=1 ↔ x i=1 := by
  have c : Family u V a (fun _ => 1) (fun _ => 1) :=
    ⟨SigmaLookup.table u V plain (fun _ _ => 1),⟨1,.of_forall fun _ => by simp⟩,
      .of_forall fun _ => by simp⟩
  exact e.iff_eq s c

#print axioms up
#print axioms up_inj
#print axioms up_eval
#print axioms Family.iff_eq
#print axioms Family.iff_one
end
end SigmaFoam
