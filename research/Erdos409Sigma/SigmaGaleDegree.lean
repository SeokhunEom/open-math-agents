import SigmaGaleIntegrate

/-! A nonzero derivative lowers the degree bound by one. -/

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

abbrev AtMost (l : Tendsto V u atTop) (k : ℕ) (Y : U u) :=
  boundedHeight l (fun i => (k:ℝ)*rate V i) Y

lemma Axis.reduce (h : Axis l a P) (y : Y∈base l a) (d : P Y≠0)
    (m : AtMost l k Y) : 0< k ∧ AtMost l (k-1) (P Y) := by
  obtain ⟨r,b⟩ := h.drop y d m.1
  have t := b.add m.2
  have p : 0< k := by
    by_contra! v
    obtain ⟨i,e,q⟩ := ((t (1/2) (by norm_num)).and
      ((rate_top l).eventually (eventually_gt_atTop 0))).exists
    rw [Nat.eq_zero_of_le_zero v,Nat.cast_zero] at e
    linarith only [q,e,height_nonneg ((P Y).rep i)]
  refine ⟨p,r,t.mono ?_⟩
  filter_upwards with i
  rw [Nat.cast_sub p,Nat.cast_one]
  exact le_of_eq (by ring)

#print axioms AtMost
#print axioms Axis.reduce
end
end SigmaGale
