import SigmaFoamScale

/-! Division by a positive subpower modulus preserves broadness and the height bound. -/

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
open SigmaIntegralPaths (within within_deg within_eval within_whole)
open SigmaDenominators (product product_pos product_small scaled)
variable {M p : ℕ → ℕ}

lemma divides (s : Seed l a) (g : Dash u V M) (p : ∀ i,0< M i) :
    Seed l (fun i => a i/M i) := by
  let rem i := a i%M i
  have t : Small u V plain rem :=
    (g.mono (b:=rem) (.of_forall fun i => (Nat.mod_lt _ (p i)).le)).small l
  have r := (g.small l).pair t
  have y : Small u V (fun i => a i/M i) a := by
    let f := fun i => a i/M i
    have h : Small u V f (fun i => (M i,rem i)) := by
      intro k
      obtain ⟨A,e,b⟩ := r k
      exact ⟨fun n _ => A n (),e.mono fun _ m _ => m (),b⟩
    exact ((h.pair (SigmaLookup.table u V f (fun _ z => z))).map
      (fun t => t.1.1*t.2+t.1.2)).congr (.of_forall fun i => Nat.div_add_mod _ _)
  have b := SigmaGale.broad_label s.broad y
  have x : ∀ᶠ i in u,0< a i/M i := by
    have w := b 0 (fun _ => {0}) (by simp)
    exact w.mono fun i v => Nat.pos_of_ne_zero (by simpa using v)
  refine ⟨x,⟨nat_mem l _,?_⟩,b⟩
  have e := SigmaDenominators.fits_mk.mp s.size.2
  apply SigmaDenominators.fits_mk.mpr
  apply e.mono
  filter_upwards [x,s.pos] with i a₀ b₀
  rw [log_nat a₀.ne',log_nat b₀.ne']
  exact sub_le_sub (log_le_nat a₀ (Nat.div_le_self ..)) le_rfl

#print axioms divides
end
end SigmaFoam
