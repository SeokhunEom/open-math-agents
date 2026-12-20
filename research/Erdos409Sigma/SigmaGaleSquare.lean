import SigmaGaleSale

/-! Every large prime occurring to order at least two must also divide the first derivative at the sample. -/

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

lemma Cheap.thin (h : Cheap m) : ∀ᶠ n in atTop,m n< n := by
  obtain ⟨k,t⟩ := h 1
  filter_upwards [t,eventually_ge_atTop 1] with n e p
  rw [one_mul] at e
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero k)).mp
    (e.trans (Nat.pow_le_pow_right p (Nat.le_succ k)))

theorem Axis.square (h : Axis l a P) (p : ∀ᶠ i in u,(q i).Prime)
    (t : ∀ᶠ i in u,0< b i) (v : ∀ᶠ i in u,V i≤ q i)
    (y : X∈base l a) (e : X=N u b*N u q^2) : Vanishes u q (P X) := by
  by_contra n
  have d : P X≠0 := by
    intro k
    apply n
    rw [k,Vanishes,zero_div]
    exact zero_mem _
  have k : ld P X∉place u q := by
    intro j
    have g : X/N u q∈place u q := by
      rw [e,sq,←mul_assoc,mul_div_cancel_right₀ _ (show N u q≠0 from prime_nz p)]
      exact mul_mem (nat_place ..) (nat_place ..)
    have z : X≠0 := by intro r;apply d;rw [r,map_zero]
    apply n
    have f := mul_mem j g
    rwa [ld,←mul_div_assoc,div_mul_cancel₀ _ z] at f
  have f : SigmaPitch.Pays u q X (ld P X) := by
    subst X
    exact SigmaPitch.regular_price p t n k
  have g := h.barrier y d (by norm_num : (0:ℝ)<1/4) (k:=4) (by norm_num) 0
  have m : ∀ᶠ i in u,0< modAt 4 0 (V i) ∧ modAt 4 0 (V i)< q i :=
    ((l.eventually (cheap 4 0).thin).and v).mono fun _ e => ⟨positive ..,e.1.trans_le e.2⟩
  have w : ∀ᶠ i in u,4*(1/4*rate V i)≤ log (q i:ℝ) := by
    filter_upwards [v,l.eventually (eventually_gt_atTop 0)] with i j b
    unfold rate
    linarith only [log_le_nat b j]
  obtain ⟨_,r,s⟩ := (g.and (sale p m f w)).exists
  exact r s

#print axioms Cheap.thin
#print axioms Axis.square
end
end SigmaGale
