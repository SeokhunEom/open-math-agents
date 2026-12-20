import SigmaGaleRepeated
import SigmaTableFactorRigidity

/-! Listed denominators force a rational square factor of a prime into the table field. -/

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

lemma rigidity (h : X∈ringAt l) (e : Y∈ringAt l)
    (p : ∀ᶠ i in u,(b i).Prime) (f : X*Y^2=N u b) : Y∈constants l := by
  let m i := (Y.rep i).num.natAbs
  let d i := (X.rep i).den*(Y.rep i).den
  have z : SigmaTables.listed u V d := SigmaTables.listed.mul h e
  have v : ∀ᶠ i in u,m i ∣ d i := by
    rw [←mk_rep X,←mk_rep Y] at f
    unfold N at f
    rw [←map_pow,←map_mul] at f
    filter_upwards [mk_eq_mk.mp f,p] with i t a₀
    have y := SigmaTableFactor.clear (q:=1) (a:=b i) (x:=X.rep i) (y:=Y.rep i)
      (by simpa using t)
    simpa [m,d] using SigmaTableFactor.discard a₀ y
  have w := SigmaTableFactor.constant l (SigmaTables.listed.dvd z v
    (.of_forall fun _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)))
  have v₀ := SigmaTableFactor.constant l (a:=fun i => (Y.rep i).den) e
  rcases SigmaTableFactor.signed u Y with y|y
  · exact y.symm ▸ div_mem w v₀
  exact y.symm ▸ neg_mem (div_mem w v₀)

#print axioms rigidity
end
end SigmaGale
