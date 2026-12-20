import SigmaReefCredit

/-! The nonsquare prime can always be adjoined at zero cost when the whole input is known. -/

namespace SigmaReef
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
open SigmaAccord (Chart Row Pays point factor)
open IntermediateField
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)

def Triples (u : Ultrafilter ℕ) (w : ℕ) (M x a q y b : ℕ → ℕ) :=
  ∀ᶠ i in u,Pair w (M i) (x i) (a i) (q i) (y i) (b i)

lemma Triples.swap (h : Triples u w M x a q y b) : Triples u w M q a x y b :=
  h.mono (fun _ e => e.swap)

lemma free (l : Tendsto M u atTop) (g : Triples u w M x a q y b)
    (h : normal u x a q∈E.acl) (z : N u a∉E.acl) : Credit l E (N u a) 0 := by
  let r := fun i => (x i*q i)^4*a i
  let j := fun _ : ℕ => 1
  have k : Fits u w M a r j j j := by
    filter_upwards [g,(SigmaFerry.diverges z).eventually (eventually_gt_atTop 256)] with i e t
    have xp := e.px.one_lt
    have qp := e.pq.one_lt
    have v : 1<(x i*q i)^4 := one_lt_pow₀ (one_lt_mul_of_lt_of_le xp qp.le) (by decide)
    have bx := (Nat.coprime_primes e.pa e.px).mpr e.xa.symm
    have bq := (Nat.coprime_primes e.pa e.pq).mpr e.qa.symm
    exact SigmaAccord.single ⟨e.pa,t,zero_lt_one.trans v,one_pos,(bx.mul_right bq).pow_right 4,.inl rfl⟩ v
  refine credit l k ?_ ?_ z ?_ le_rfl (.of_forall fun _ => by simp [j])
  · have t : N u r*N u a=(normal u x a q)^2 := by
      simp only [r,SigmaCargo.normal,show (4:ℕ)=2+2 by decide,pow_add,sq,N_mul]
      ring
    rw [t]
    exact pow_mem h _
  · rw [show N u j=1 from one u]
    exact one_mem _
  filter_upwards [g] with i e
  exact (Nat.le_mul_of_pos_right _ (pow_pos (mul_pos e.px.pos e.pq.pos) 2)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans e.cap)

#print axioms Triples
#print axioms Triples.swap
#print axioms free
end
end SigmaReef
