import SigmaFoamNodes

/-! A nearest rounded root projection certifies an explicit root-free disk. -/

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
variable {w : ℤ} {ρ : ℝ}
open SigmaRange (Dash)
variable {Y : ℕ → ℕ → ℕ} {C₀ : ℕ → ℤ} {R₀ : ℕ → ℝ}
variable {E : ℕ → ℤ} {v : ℤ}

lemma gap_eq (t : ℕ) (v : ℤ) : (gap t v:ℝ)=|(t:ℝ)-v| := by
  unfold gap
  rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast]

lemma disk (h : I≠0) (p : ∀ w∈nodes I,gap t v≤ gap t w) :
    Safe I t ((gap t v:ℝ)-2) := by
  intro z e f
  have g : z∈(I.map (Int.castRingHom ℂ)).roots.toFinset := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots ((Polynomial.map_ne_zero_iff
      (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr h),IsRoot,eval_map]
    exact f
  have b := p ⌊z.re⌋ (mem_insert_of_mem (mem_image_of_mem (fun z : ℂ => ⌊z.re⌋) g))
  have c : (gap t v:ℝ)≤ gap t ⌊z.re⌋ := by exact_mod_cast b
  rw [gap_eq t ⌊z.re⌋] at c
  have r := (Complex.abs_re_le_norm _).trans e
  rw [Complex.sub_re,Complex.natCast_re,abs_le] at r
  rcases le_abs.mp c with d|d <;> linarith [Int.floor_le z.re,Int.lt_floor_add_one z.re]

#print axioms gap_eq
#print axioms disk
end
end SigmaFoam
