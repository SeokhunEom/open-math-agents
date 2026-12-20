import SigmaGaleSquare

/-! Evaluate a polynomial over the field of tables at any integer, retaining a table denominator. -/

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
open SigmaPlace (place nat_place prime_nz table_mem fall_mem fall_table)
open SigmaSpin (Vanishes)
open SigmaTables (ringAt)
open SigmaPitch (due earnings)
open SigmaRank (unit_nat)
open ArithmeticJacobian
variable {q b r₀ : ℕ → ℕ} {D₀ : Derivation ℚ (U u) (U u)}

lemma table (l : Tendsto V u atTop) (a : ℕ → ℕ) (f : Polynomial (constantField l)) :
    aeval (N u a) f∈ringAt l := by
  induction f using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add];exact add_mem a b
  | monomial n c =>
    rw [aeval_monomial]
    exact mul_mem ((ringAt l).algebraMap_mem (⟨c,c.property⟩ : constants l))
      (pow_mem (SigmaTables.includes (SigmaDenominators.nat_mem l a)) _)

lemma local_eval (p : ∀ᶠ i in u,(q i).Prime) (j : ¬Small u V plain q)
    (a : ℕ → ℕ) (f : Polynomial (constantField l)) :
    aeval (N u a) f∈place u q := table_mem p j (table l a f)

lemma coprime (p : ∀ᶠ i in u,(q i).Prime) (j : ¬Small u V plain q)
    {f g : Polynomial (constantField l)} (c : IsCoprime f g)
    (v : Vanishes u q (aeval (N u a) f)) (w : Vanishes u q (aeval (N u a) g)) : False := by
  obtain ⟨t,s,e⟩ := c
  have r := congrArg (aeval (N u a)) e
  rw [map_add,map_mul,map_mul,map_one,mul_comm (aeval _ t),mul_comm (aeval _ s)] at r
  have x := add_mem (SigmaSpin.vanish_mul v (local_eval p j a t))
    (SigmaSpin.vanish_mul w (local_eval p j a s))
  rw [←add_div,r,one_div] at x
  exact SigmaPlace.no_inverse p x

#print axioms table
#print axioms local_eval
#print axioms coprime
end
end SigmaGale
