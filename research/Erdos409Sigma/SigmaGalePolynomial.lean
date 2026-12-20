import SigmaGaleDegree

/-! Every regular algebraic function of a broad seed is polynomial in that seed, with a sharp degree bound. -/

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
open Polynomial
variable {F : Type} [Field F] [CharZero F]

theorem Axis.polynomial (h : Axis l a P) (y : Y∈base l a) (m : AtMost l k Y) :
    ∃ f : Polynomial (constantField l),f.natDegree≤ k ∧ aeval (N u a) f=Y := by
  induction k using Nat.strong_induction_on generalizing Y with
  | h k ih =>
    by_cases d : P Y=0
    · exact ⟨C (⟨_,h.constant y d⟩ : constantField l),by simp,by rw [aeval_C];rfl⟩
    obtain ⟨p,v⟩ := h.reduce y d m
    obtain ⟨f,b,e⟩ := ih (k-1) (by omega) (h.closed y) v
    obtain ⟨g,r⟩ := primitive f
    have a₀ := evaluates l a g
    have t : Y-aeval (N u a) g∈constantField l := h.constant (sub_mem y a₀) (by
      rw [map_sub,h.chain,r,e,sub_self])
    refine ⟨C (⟨_,t⟩ : constantField l)+g,natDegree_add_le .. |>.trans ?_,?_⟩
    · rw [←r,natDegree_derivative] at b
      rw [natDegree_C]
      omega
    rw [map_add,aeval_C]
    exact sub_add_cancel _ _

theorem polynomial (s : Seed l a) (y : Y∈base l a) (m : AtMost l k Y) :
    ∃ f : Polynomial (constantField l),f.natDegree≤ k ∧ aeval (N u a) f=Y := by
  obtain ⟨P,h⟩ := axis_exists s
  exact h.polynomial y m

#print axioms Axis.polynomial
#print axioms polynomial
end
end SigmaGale
