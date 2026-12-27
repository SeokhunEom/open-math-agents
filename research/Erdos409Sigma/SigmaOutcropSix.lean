import SigmaOutcropAll
import SigmaCliffAll

/-! A sextic transition handles three equal primes in the square part.
No residue condition modulo three on the repeated prime is needed. -/

namespace SigmaOutcrop
noncomputable section
open Filter Finset ArithmeticFunction
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped ArithmeticFunction.sigma Nat Classical
open IntermediateField Polynomial
open SigmaWake (test passes Transition)
open SigmaSail (All)
variable {u : Ultrafilter ℕ} {M x Y a q y b : ℕ → ℕ}
variable {E : IntermediateField ℚ (U u)}

def sextic : ℚ[X] := X^6+X^5+X^4+X^3+X^2+X+1

lemma six : test 6 sextic≠0 := by
  apply passes (by decide)
  have h : sextic.natDegree=6 := by unfold sextic;compute_degree!
  rw [h]
  decide

lemma lift_six (h : ∀ᶠ i in u,b i*y i^2+1=
    (a i+1)*(q i^6+q i^5+q i^4+q i^3+q i^2+q i+1)) :
    (N u a+1)*aeval (N u q) sextic-1=N u b*N u y^2 := by
  simp only [sextic,map_add,map_pow,aeval_X,map_one]
  unfold N
  rw [sub_eq_iff_eq_add]
  simp only [←map_one (liftQ u),←map_mul,←map_add,←map_pow]
  apply mk_eq_mk.mpr
  filter_upwards [h] with i e
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.one_apply]
  exact_mod_cast e.symm

section
variable {M x Y a q y b : ℕ}

lemma six_sum (pa : a.Prime) (pq : q.Prime) (d : a≠q) :
    σ 1 (a*q^6)=(a+1)*(q^6+q^5+q^4+q^3+q^2+q+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes pa pq).mpr d).pow_right 6),
    sigma_prime pa,sigma_one_apply_prime_pow pq]
  simp only [sum_range_succ,sum_range_zero]
  ring

structure Sixth (M x Y a q y b : ℕ) : Prop where
  shape : SevenAt M x a q q q
  cap : x≤ M^10
  step : Y+1=σ 1 x
  py : y.Prime
  high : M≤ y
  pos : 0< b
  output : Y=b*y^2

lemma Sixth.input (w : Sixth M x Y a q y b) : x=a*q^6 :=
  w.shape.eq.trans (by ring)

lemma Sixth.formula (w : Sixth M x Y a q y b) :
    b*y^2+1=(a+1)*(q^6+q^5+q^4+q^3+q^2+q+1) := by
  rw [←w.output,w.step,w.input,six_sum w.shape.pa w.shape.pq w.shape.aq]

end

lemma transition (l : Tendsto M u atTop)
    (g : ∀ᶠ i in u,Sixth (M i) (x i) (Y i) (a i) (q i) (y i) (b i)) :
    Transition u M 10 6 sextic q a y b := by
  refine ⟨by decide,six,?_,?_,?_,g.mono fun _ t => t.py,g.mono fun _ t => t.high,
    g.mono fun _ t => t.pos,lift_six (g.mono fun _ t => t.formula)⟩
  · filter_upwards [g] with i t
    exact ⟨t.shape.pq.pos,t.shape.pa.pos,
      ((Nat.coprime_primes t.shape.pa t.shape.pq).mpr t.shape.aq).symm⟩
  · filter_upwards [l.eventually (eventually_ge_atTop 6),g] with i m t
    exact t.shape.pq.coprime_iff_not_dvd.mpr fun h =>
      (m.trans_lt t.shape.lq).not_ge (Nat.le_of_dvd (by decide) h)
  filter_upwards [g] with i t
  exact ⟨t.shape.la.le.trans (Nat.le_mul_of_pos_right _ (pow_pos t.shape.pq.pos _)),
    t.input ▸ t.cap⟩

lemma all_pow {k : ℕ} (p : All u E q) : All u E (fun i => q i^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact All.single (by rw [SigmaCargo.one];exact one_mem E) (.of_forall fun _ => .inl rfl)
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul p

theorem forward (l : Tendsto M u atTop)
    (g : ∀ᶠ i in u,Sixth (M i) (x i) (Y i) (a i) (q i) (y i) (b i))
    (h : ¬SigmaReef.Full l E) (p : N u x∈E.acl) :
    N u a∈E.acl ∧ N u q∈E.acl ∧ N u Y∈E.acl ∧ All u E.acl x := by
  have w := transition l g
  rw [N_eq (g.mono fun _ t => t.input),N_mul,SigmaWake.N_pow] at p
  have v : N u q∈E.acl := by
    by_contra e
    exact h (w.full l p e)
  have f := E.acl.div_mem p (pow_mem v 6)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ w.qnz)] at f
  refine ⟨f,v,?_,?_⟩
  · rw [N_eq (g.mono fun _ t => t.output),N_mul,SigmaWake.N_pow]
    exact w.out f v
  have da := All.single f (g.mono fun _ t => .inr t.shape.pa)
  have dq := All.single v (g.mono fun _ t => .inr t.shape.pq)
  intro z d
  exact da.mul (all_pow (k:=6) dq) z ((d.and g).mono fun _ t => by
    simpa only [t.2.input] using t.1)

#print axioms sextic
#print axioms six
#print axioms lift_six
#print axioms six_sum
#print axioms Sixth.mk
#print axioms Sixth.input
#print axioms Sixth.formula
#print axioms transition
#print axioms all_pow
#print axioms forward

end
end SigmaOutcrop

