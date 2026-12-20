import SigmaFoamFollow
import SigmaFoamHorizon

/-! A finite window requires the one-step test only at shifts bounded by its horizon. -/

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

lemma bounded {E : ℕ → ℕ → Prop} (g : Dash u V m)
    (s : ∀ j : ℕ → ℕ,(∀ᶠ i in u,j i≤ m i) → (∀ᶠ i in u,∀ b< j i,E i b) → ∀ᶠ i in u,E i (j i)) :
    ∀ᶠ i in u,∀ b≤ m i,E i b := by
  have e : ∀ᶠ i in u,∀ b≤ m i,b≤ m i → E i b := by
    apply horizon (E:=fun i b => b≤ m i → E i b) g
    intro j _ h
    by_cases v : ∀ᶠ i in u,j i≤ m i
    · have p := s j v ((h.and v).mono fun _ z n y => z.1 n y (y.le.trans z.2))
      exact p.mono fun _ w _ => w
    exact (Ultrafilter.eventually_not.mpr v).mono fun _ t u => (t u).elim
  exact e.mono fun _ h b w => h b w w

lemma family_int (v : Small u V plain J) (m : ∀ᶠ i in u,(J i).natDegree≤ k)
    (e : ∀ᶠ i in u,eval (a i:ℤ) (J i)=x i) : Family u V a x (fun i => up (J i)) := by
  refine ⟨v.map up,⟨k+1,?_⟩,e.mono fun i t => up_eval.mpr t⟩
  exact m.mono fun i h => Nat.lt_succ_of_le (natDegree_map_le.trans h)

lemma path_small (l : Tendsto V u atTop) (v : Small u V plain J) (c : Small u V plain C₀)
    (h : Dash u V m) : Small u V plain (fun i => path (C₀ i) (J i) (m i)) :=
  ((c.pair v).pair (h.small l)).map (fun t => path t.1.1 t.1.2 t.2)

#print axioms bounded
#print axioms family_int
#print axioms path_small
end
end SigmaFoam
