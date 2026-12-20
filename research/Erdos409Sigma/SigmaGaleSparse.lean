import SigmaDuneRow
import SigmaOrderedFibre

/-! A collection of distinct values gives the one-coordinate avoidance hypothesis. -/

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

open MvPolynomial

abbrev single (a : ℕ → ℕ) (i : ℕ) (_ : Fin 1) := a i

lemma sparse [Fintype I] (p : I → ℕ) (e : Function.Injective p)
    (b : 2*d ≤ Fintype.card I) :
    Sparse (fun i (_ : Fin 1) => p i) d 2 := by
  intro g h v
  let S := univ.filter fun i => aeval (fun _ => (p i:ℚ)) g=0
  change 2*S.card≤_
  have q : g.totalDegree ≤ d := by
    rw [totalDegree_le_iff]
    intro x r
    have u := (mem_restrictDegree _ _ _).mp h _ r 0
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_one]
    exact u
  have t := SigmaOrdered.small_fibre v q (S.image p)
  rw [card_image_of_injective _ e] at t
  refine (Nat.mul_le_mul_left _ (t ?_)).trans b
  intro x m
  obtain ⟨i,k,rfl⟩ := mem_image.mp m
  rw [←aeval_eq_eval]
  exact (mem_filter.mp k).2

#print axioms sparse
end
end SigmaGale
