import SigmaGaleTable

/-! A large prime that is absent from the tables must come from the repeated factor of the polynomial. -/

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

lemma repeated (h : Axis l a P) (p : ∀ᶠ i in u,(q i).Prime) (j : ¬Small u V plain q)
    {f g : Polynomial (constantField l)} (c : IsCoprime g (derivative g))
    (v : Vanishes u q (aeval (N u a) (f*g))) (w : Vanishes u q (P (aeval (N u a) (f*g))))
    (n : aeval (N u a) f≠0) : (aeval (N u a) f)⁻¹∉place u q := by
  intro e
  rw [map_mul] at v
  have t := SigmaSpin.vanish_mul v e
  rw [mul_right_comm,mul_inv_cancel₀ n,one_mul] at t
  apply coprime p j c t
  rw [map_mul,Derivation.leibniz,h.chain,h.chain,smul_eq_mul,smul_eq_mul] at w
  have d := SigmaSpin.vanish_mul t (local_eval p j a (derivative f))
  have o := sub_mem w d
  rw [←sub_div,add_sub_cancel_right] at o
  have u₀ := SigmaSpin.vanish_mul o e
  rwa [mul_right_comm,mul_inv_cancel₀ n,one_mul] at u₀

theorem Axis.factor (h : Axis l a P) (p : ∀ᶠ i in u,(q i).Prime)
    (j : ¬Small u V plain q) (s : ∀ᶠ i in u,0< b i) (t : ∀ᶠ i in u,V i≤ q i)
    {f g : Polynomial (constantField l)} (c : IsCoprime g (derivative g))
    (e : aeval (N u a) (f^2*g)=N u b*N u q^2) : (aeval (N u a) f)⁻¹∉place u q := by
  have v : Vanishes u q (aeval (N u a) (f^2*g)) := by
    rw [e,Vanishes,sq,←mul_assoc,mul_div_cancel_right₀ _ (show N u q≠0 from prime_nz p)]
    exact mul_mem (nat_place ..) (nat_place ..)
  have w := h.square p s t (evaluates l a _) e
  have n : aeval (N u a) (f^2)≠0 := by
    rw [map_mul] at e
    exact left_ne_zero_of_mul (e.trans_ne (mul_ne_zero
      (mk_ne_zero.mpr (s.mono fun _ x => Nat.cast_ne_zero.mpr x.ne')) (pow_ne_zero _ (prime_nz p))))
  have z := repeated h p j c v w n
  rw [map_pow,←inv_pow] at z
  exact fun e => z (pow_mem e 2)

#print axioms repeated
#print axioms Axis.factor
end
end SigmaGale
