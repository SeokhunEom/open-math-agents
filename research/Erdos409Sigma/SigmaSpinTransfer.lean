import SigmaSpinFixedDivisor

/-! When the original derivative vanishes, the reduced equation holds and a constant has positive order. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog SigmaVojta
open scoped Classical
open SigmaPlace
open SigmaGenericPair (variableAt)
open SigmaLookup (rate rate_top)
open SigmaLocalization (weight drop weigh valuation)
open Real (log)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {m n : ℕ} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
variable (h : Sample u D s a q r y)

lemma geo_in (a : ℕ → ℕ) : G (N u a)∈place u y :=
  add_mem (add_mem (pow_mem (nat_place u y a) _) (nat_place u y a)) (one_mem _)

lemma mapped_scalar (p : ∀ᶠ i in u,(y i).Prime) (l : Tendsto y u atTop) (c : ℚ) : (c:U u)∈place u y := by
  let k := (liftQ u).comp (Pi.constRingHom ℕ ℚ)
  rw [←show k c=(c:U u) by exact map_ratCast k c]
  apply (clear_mk _ _).mpr
  filter_upwards [l.eventually (eventually_gt_atTop c.den),p] with i t v
  change (y i).Coprime c.den
  exact v.coprime_iff_not_dvd.mpr fun d => t.not_ge (Nat.le_of_dvd c.den_pos d)

include h in
theorem Sample.transfer (l : Tendsto y u atTop)
    (m : output (N u a) (N u q) (N u r)/N u y∈place u y)
    (v : D (output (N u a) (N u q) (N u r))/N u y∈place u y) :
    second (s:U u) (N u q) (N u r)/N u y∈place u y := by
  let j := (N u q+2)*G (N u r)+(s:U u)*(N u r+2)*G (N u q)
  have e : (2:U u)∈place u y := by simp
  have g : j∈place u y :=
    add_mem (mul_mem (add_mem (nat_place _ _ _) e) (geo_in _))
      (mul_mem (mul_mem (mapped_scalar h.py l _) (add_mem (nat_place _ _ _) e)) (geo_in _))
  have id : second (s:U u) (N u q) (N u r) =
      D (output (N u a) (N u q) (N u r))*(G (N u q)*G (N u r))+
      output (N u a) (N u q) (N u r)*j := by
    have k := (flow D).advance (a:=N u a) (q:=N u q) (r:=N u r) (s:=s) h.ca h.cq h.cr
    unfold second j
    change D _ * _ = 2*(1+(s:U u))*_ - _ at k
    rw [show algebraMap ℚ (U u) s=(s:U u) from rfl] at k
    linear_combination -k
  rw [id,add_div,mul_div_right_comm,mul_div_right_comm (output ..)]
  exact add_mem (mul_mem v (mul_mem (geo_in _) (geo_in _))) (mul_mem m g)

#print axioms geo_in
#print axioms mapped_scalar
#print axioms Sample.transfer
end
end SigmaSpin
