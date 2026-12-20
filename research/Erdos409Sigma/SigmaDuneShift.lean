import SigmaDuneLimit

/-! The affine congruence yields a new integral coordinate with first derivative equal to the reciprocal modulus. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}
open SigmaSum
open SigmaDouble (Columns prod_price shared_price expense area by_pairs vars along)
open SigmaVolumeModel SigmaRelativeBudget

open SigmaVolumeTest
variable {s : ℕ → A → ℕ} {H : ℕ → ℝ} {δ : ℝ}
open SigmaDouble (lift liftprod)
open SigmaDouble (along_a along_q)
variable [CharZero F] {s : A → F} {d : Columns A I → Derivation ℚ F F}
variable {a q w : I → F} {M : F} {f g : I → J → F}
open SigmaDouble (initial_a initial_q inside along_fixed Match)
open SigmaRelativeBudget
variable {B C : F} {E : Type} [Field E] [CharZero E]
variable {T : Set E} {P Q : Derivation ℚ E E} {X Y : J → E} {R : E} {φ : I → E →+* F}

structure Shift (s : A → F) (M B C : F) (a q w : I → F) : Prop where
  modulus : M∈Hull s
  offset : B∈Hull s
  slope : C∈Hull s
  ne : M≠0
  hash : ∀ i,M*w i=B+(a i+C*q i)

lemma Shift.member (h : Shift s M B C a q w) (i) : w i ∈ Hull (vars s a q) := by
  rw [show w i = (B+(a i+C*q i))/M from (eq_div_iff h.ne).mpr
    ((mul_comm _ _).trans (h.hash i))]
  exact div_mem (add_mem (inside s a q h.offset)
    (add_mem (initial_a _ _ _ _) (mul_mem (inside s a q h.slope) (initial_q _ _ _ _))))
    (inside s a q h.modulus)

lemma Shift.affine (h : Shift s M B C a q w) (c : Coordinates (vars s a q) d)
    (i j : I) (k) : along d i k (w j) =
    (along d i k (a j) + C*along d i k (q j))/M := by
  have e := congrArg (along d i k) (h.hash j)
  rw [Derivation.leibniz,map_add,map_add,Derivation.leibniz,along_fixed c _ _ h.modulus,
    along_fixed c _ _ h.offset,along_fixed c _ _ h.slope] at e
  simp only [smul_eq_mul,mul_zero,zero_add,add_zero] at e
  exact (eq_div_iff h.ne).mpr ((mul_comm _ _).trans e)

#print axioms Shift.member
#print axioms Shift.affine
end
end SigmaDune
