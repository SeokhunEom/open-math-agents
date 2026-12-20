import SigmaGaleDivide

/-! Two large fresh squared primes in a polynomial input force the unpaired prime into the seed field. -/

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

theorem Axis.capture (h : Axis l a P) (p : ∀ᶠ i in u,(q i).Prime) (p' : ∀ᶠ i in u,(r i).Prime)
    (dis : ∀ᶠ i in u,q i≠r i) (j : ¬Small u V plain q) (j' : ¬Small u V plain r)
    (t : ∀ᶠ i in u,V i≤ q i) (t' : ∀ᶠ i in u,V i≤ r i) (p₀ : ∀ᶠ i in u,(b i).Prime)
    (f : Polynomial (constantField l)) (e : aeval (N u a) f=N u b*(N u q*N u r)^2) :
    N u b∈base l a := by
  obtain ⟨d,g,k,w⟩ := exists_sq_mul_squarefree f
  rw [←k] at e
  have c : IsCoprime g (derivative g) := PerfectField.separable_iff_squarefree.mpr w
  have v := h.factor (f:=d) (b:=fun i => b i*r i^2) p j
    ((p₀.and p').mono fun _ z => Nat.mul_pos z.1.pos (pow_pos z.2.pos _)) t c
    (by rw [e,N_mul,SigmaWake.N_pow];ring)
  have v' := h.factor (f:=d) (b:=fun i => b i*q i^2) p' j'
    ((p₀.and p).mono fun _ z => Nat.mul_pos z.1.pos (pow_pos z.2.pos _)) t' c
    (by rw [e,N_mul,SigmaWake.N_pow];ring)
  have u₀ := fall_two p p' dis v v' (table l a d)
  rw [map_mul,map_pow] at e
  have y : aeval (N u a) g*(aeval (N u a) d/(N u q*N u r))^2=N u b := by
    rw [div_pow,←mul_div_assoc,mul_comm (aeval _ g),e,mul_div_cancel_right₀ _
      (pow_ne_zero 2 (show N u q*N u r≠0 from mul_ne_zero (prime_nz p) (prime_nz p')))]
  have x := rigidity (table l a g) u₀ p₀ y
  rw [←y]
  exact mul_mem (evaluates l a g) (pow_mem (SigmaQuota.lower (constantField l) (variableAt u a) x) _)

#print axioms Axis.capture
end
end SigmaGale
