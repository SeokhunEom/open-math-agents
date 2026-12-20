import SigmaWakePair

/-! The two coprime coordinates survive separately at the moving prime and generate a bounded ring. -/

namespace SigmaWake
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes mapped_scalar)
open SigmaPitch (Pays)
open Polynomial
variable {P : ℚ[X]} {R K : Type} [Field R] [CharZero R] [CommRing K] [Algebra ℚ K]
variable {σ : K →ₐ[ℚ] U u} {φ : K →ₐ[ℚ] R} {T A W : K}
variable {H : IntermediateField ℚ (U u)} {s : U u}

lemma survive (p : ∀ᶠ i in u,(y i).Prime) (g : ∀ᶠ i in u,0< q i ∧ 0< a i ∧ (q i).Coprime (a i)) :
    ¬Vanishes u y (N u q) ∨ ¬Vanishes u y (N u a) := by
  have r (t : ℕ → ℕ) (e : ∀ᶠ i in u,0< t i) (h : ∀ᶠ i in u,(y i).Coprime (t i)) :
      ¬Vanishes u y (N u t) :=
    (show invertible u y (N u t) from
      ⟨mk_ne_zero.mpr (e.mono fun _ b => Nat.cast_ne_zero.mpr b.ne'),
       nat_place ..,nat_inverse h e⟩).residue p
  by_cases h : ∀ᶠ i in u,(y i).Coprime (q i)
  · exact .inl (r _ (g.mono fun _ k => k.1) h)
  refine .inr (r _ (g.mono fun _ k => k.2.1) ?_)
  filter_upwards [p,g,Ultrafilter.eventually_not.mpr h] with i j b v
  exact b.2.2.coprime_dvd_left (by_contra fun e => v (j.coprime_iff_not_dvd.mpr e))

abbrev inputs (u : Ultrafilter ℕ) (q a : ℕ → ℕ) :=
  Algebra.adjoin ℚ ({N u q,N u a} : Set (U u))

lemma consists {L : Type} [SetLike L (U u)] [SubringClass L (U u)] {R₀ : L}
    (cq : N u q∈R₀) (ca : N u a∈R₀) (b : ∀ c : ℚ,(c:U u)∈R₀)
    (f : inputs u q a) : (f:U u)∈R₀ := by
  obtain ⟨f,h⟩ := f
  change f∈R₀
  change f∈Algebra.adjoin ℚ ({N u q,N u a} : Set (U u)) at h
  induction h using Algebra.adjoin_induction with
  | mem _ d => rcases d with rfl|rfl <;> assumption
  | algebraMap x => exact b x
  | add _ _ _ _ j k => exact add_mem j k
  | mul _ _ _ _ j k => exact mul_mem j k

#print axioms survive
#print axioms inputs
#print axioms consists
end
end SigmaWake
