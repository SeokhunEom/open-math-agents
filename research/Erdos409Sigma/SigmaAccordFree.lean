import SigmaAccordSimple

/-! A fresh cofactor can be adjoined at zero local cost by squaring the input. -/

namespace SigmaAccord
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
open Finset IntermediateField
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}
variable {T : Set (U u)} {x a c y b q : ℕ → ℕ}
open SigmaCargo (Scale Mark root Paid Pair pairs normal normal_swap one)

lemma large (z : N u a∉field l T) : ∀ᶠ i in u,256< a i := by
  have e (j : Fin 257) : ∀ᶠ n in u,¬a n=j.val := by
    apply Ultrafilter.eventually_not.mpr
    intro b
    have m : N u (fun _ => j.val)=(j.val:U u) := by
      change liftQ u (j.val:ℕ → ℚ)=_
      exact map_natCast (liftQ u) _
    exact z (by rw [N_eq b,m];exact IntermediateField.natCast_mem (field l T) _)
  filter_upwards [eventually_all.mpr e] with n k
  by_contra! t
  exact k ⟨a n,by omega⟩ rfl

def aux (a x q : ℕ → ℕ) : Mark :=
  ⟨a,fun i => (x i*q i)^4*a i,fun _ => 1,fun _ => 1,fun _ => 1⟩

lemma start (g : pairs u V L w x a q y b) (h : normal u x a q∈field l T)
    (z : N u a∉field l T) : Ready w l L T (aux a x q) := by
  refine ⟨?_,?_,?_,?_,z⟩
  · filter_upwards [g,large z] with i e t
    have xp := e.px.one_lt
    have qp := e.pq.one_lt
    have v : 1<(x i*q i)^4 := one_lt_pow₀ (one_lt_mul_of_lt_of_le xp qp.le) (by decide)
    have bx := (Nat.coprime_primes e.pa e.px).mpr e.xa.symm
    have bq := (Nat.coprime_primes e.pa e.pq).mpr e.qa.symm
    exact single ⟨e.pa,t,zero_lt_one.trans v,one_pos,(bx.mul_right bq).pow_right 4,.inl rfl⟩ v
  · filter_upwards [g] with i e
    exact (Nat.le_mul_of_pos_right _ (pow_pos (mul_pos e.px.pos e.pq.pos) 2)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans e.cap)
  · change N u (fun i => (x i*q i)^4*a i)*N u a∈field l T
    have e : N u (fun i => (x i*q i)^4*a i)*N u a=(normal u x a q)^2 := by
      simp only [SigmaCargo.normal,show (4:ℕ)=2+2 by decide,pow_add,sq,N_mul]
      ring
    rw [e]
    exact pow_mem h _
  change N u (fun _ => 1)∈field l T
  rw [one]
  exact one_mem _

#print axioms large
#print axioms start
end
end SigmaAccord
