import SigmaGalePolynomial

/-! At a prime missed by the modulus, a pole of the logarithmic derivative yields the same return after scaling. -/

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

lemma sale (p : ∀ᶠ i in u,(q i).Prime) (m : ∀ᶠ i in u,0< M i ∧ M i< q i)
    (h : SigmaPitch.Pays u q X (ld P X)) (w : ∀ᶠ i in u,4*(ε*rate V i)≤ log (q i:ℝ)) :
    ∀ᶠ i in u,Pays (X.rep i) (M i*(P X).rep i) (4*(ε*rate V i)) := by
  have g : ∀ᶠ i in u,(P X).rep i/X.rep i=(ld P X).rep i := by
    apply mk_eq_iff.mp
    change liftQ u ((P X).rep/X.rep)=_
    rw [liftQ,mk_div,mk_rep,mk_rep,ld]
  filter_upwards [p,m,h,w,g] with i a f r j d
  refine ⟨_,_,j,earnings _,?_⟩
  intro v t
  cases v with
  | inf v =>
    rw [SigmaPitch.at_infinity] at t
    exact (lt_irrefl _ t).elim
  | fin v =>
    rw [SigmaPitch.at_prime] at t ⊢
    have e := a.coprime_iff_not_dvd.mpr fun b => f.2.not_ge (Nat.le_of_dvd f.1 b)
    rw [SigmaExcess.income,mul_div_assoc,d,map_mul,Place.abv_fin,unit_nat t f.1 e,one_mul]
    exact le_sub_iff_add_le.mpr (r v t)

#print axioms sale
end
end SigmaGale
