import SigmaGaleDrop

/-! Polynomial antiderivatives and their behavior on the seed coordinate. -/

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

lemma primitive (f : F[X]) : ∃ g : F[X],derivative g=f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p',e⟩ := hp
    obtain ⟨q',v⟩ := hq
    exact ⟨p'+q',by rw [map_add,e,v]⟩
  | monomial n c =>
    have p : (n:F)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    exact ⟨monomial (n+1) (c/(n+1:F)),by rw [derivative_monomial_succ,div_mul_cancel₀ _ p]⟩

lemma Axis.chain (h : Axis l a P) (f : Polynomial (constantField l)) :
    P (aeval (N u a) f)=aeval (N u a) (derivative f) := by
  have e := (SigmaPitch.based P h.fix).map_aeval f (N u a)
  change P (aeval (N u a) f)=aeval (N u a) (derivative f) • P (N u a) at e
  rwa [h.unit,smul_eq_mul,mul_one] at e

lemma evaluates (l : Tendsto V u atTop) (a : ℕ → ℕ) (f : Polynomial (constantField l)) :
    aeval (N u a) f∈base l a :=
  SigmaSharp.evaluate_mem (SigmaQuota.lower (constantField l) (variableAt u a))
    (SigmaQuota.enters (constantField l) (variableAt u a)) f

#print axioms primitive
#print axioms Axis.chain
#print axioms evaluates
end
end SigmaGale
