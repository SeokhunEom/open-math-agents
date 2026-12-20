import SigmaGaleBroad
import SigmaGaleSize

/-! At a boundary sample, one algebraic dependence on a near-linear integer suffices for all fixed future divisors. -/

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
open SigmaReef (Triples)
open SigmaDune (Outside)
variable {y z₀ c₀ x t₀ : ℕ → ℕ}
open SigmaSail (Row Possible All Track Interior states)
variable {W₀ : ℕ → ℕ → ℕ} {p H K : ℕ → ℕ}

def Series (l : Tendsto V u atTop) (a : ℕ → ℕ) (W₀ : ℕ → ℕ → ℕ) :=
  ∀ j (q : ℕ → ℕ),(∀ᶠ i in u,q i∣W₀ j i) →
    ∃ f : Polynomial (constantField l),f.natDegree≤8 ∧ aeval (N u a) f=N u q

theorem window (s : SigmaSail.Sample u x V H K p) (v : Interior u H m)
    (h : ∀ᶠ i in u,0< a i) (w : boundedHeight s.top (rate V) (N u a))
    (y : N u (fun i => x (p i+m i))∈base s.top a) :
    Seed s.top a ∧ Series s.top a (states x p m) := by
  have b := seed h w (s.broad (v 0 |>.mono fun _ e => by omega)) y
  have d := s.track v
  refine ⟨b,?_⟩
  intro j q z
  exact polynomial b (run b d y j q z) (upper (d j) z s.top)

#print axioms Series
#print axioms window
end
end SigmaGale
