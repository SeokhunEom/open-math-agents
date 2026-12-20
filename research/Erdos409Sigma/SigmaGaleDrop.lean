import SigmaGaleDifference

/-! The derivative of every regular algebraic function is regular and, unless zero, drops one full height unit. -/

namespace SigmaGale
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
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}
open SigmaOrbit (boundedHeight)
open SigmaExcess (den_eq)
open SigmaDenominators (regular mem_regular)
variable {B₀ : ℕ → ℝ}

theorem Axis.drop (h : Axis l a P) (y : Y∈base l a) (d : P Y≠0) (r : Y∈regular l) :
    P Y∈regular l ∧ Tiny u (rate V) (fun i => height ((P Y).rep i)+rate V i-height (Y.rep i)) := by
  have f (c : ℝ) (p : 0< c) :
      ∀ᶠ i in u,den ((P Y).rep i)≤12*(c*rate V i) ∧
        height ((P Y).rep i)+rate V i≤ height (Y.rep i)+30*(c*rate V i) := by
    obtain ⟨k,t⟩ := exists_nat_gt (1/c)
    have g : 1≤((k:ℝ)+1)*c := by linarith only [(div_lt_iff₀ p).mp t,p]
    have n : Y≠0 := by intro z;apply d;rw [z,map_zero]
    filter_upwards [h.barrier y d p g 0,h.barrier y d p g 1,away n,away d,
      l.eventually (eventually_gt_atTop 0),mem_regular.mp r c p] with i u₁ u₂ n₀ d₀ s o
    rw [←den_eq] at o
    exact both n₀ d₀ (positive k 0 _) (positive k 1 _)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)) (close 0 g s) o u₁ u₂
  constructor
  · apply mem_regular.mpr
    intro c p
    filter_upwards [f (c/12) (by positivity)] with i t
    rw [←den_eq]
    linarith only [t.1]
  intro c p
  filter_upwards [f (c/30) (by positivity)] with i t
  linarith only [t.2]

#print axioms Axis.drop
end
end SigmaGale
