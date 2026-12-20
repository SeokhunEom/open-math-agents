import SigmaGaleWindow
import SigmaCofactorHeight

/-! Any one of the three initial prime factors has the required height, and dependence on it gives uniform polynomial degree eight. -/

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

lemma near (s : SigmaSail.Sample u x V H K p) (h : ∀ᶠ i in u,0< a i)
    (w : ∀ᶠ i in u,a i≤ H i^(K i+16)) :
    boundedHeight s.top (rate V) (N u a) := by
  apply SigmaCofactor.small_height (d:=fun i => K i/16) s.top _ h
  · filter_upwards [w,s.long.eventually (eventually_ge_atTop 1)] with i b t
    rw [s.scale]
    refine (Nat.pow_le_pow_left b _).trans ?_
    rw [←pow_mul,←pow_mul]
    apply Nat.pow_le_pow_right t
    rw [add_mul,mul_add,mul_one]
    omega
  exact tendsto_atTop.2 fun k => (s.tight.eventually (eventually_ge_atTop (16*k))).mono
    fun _ e => by omega

theorem start (s : SigmaSail.Sample u x V H K p) (h : ∀ᶠ i in u,0< a i)
    (w : ∀ᶠ i in u,a i≤ H i^(K i+16))
    (y : N u (fun i => x (p i))∈base s.top a) :
    Seed s.top a ∧ Series s.top a (fun j i => x (p i+j)) := by
  have v : Interior u H (fun _ => 0) := by
    intro j
    simpa using s.long.eventually (eventually_gt_atTop j)
  have e : states x p (fun _ => 0)=(fun j i => x (p i+j)) := by
    funext j i
    simp [states]
  rw [←e]
  exact window s v h (near s h w) y

#print axioms near
#print axioms start
end
end SigmaGale
