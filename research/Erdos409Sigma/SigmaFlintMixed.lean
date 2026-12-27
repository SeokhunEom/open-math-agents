import SigmaFlintReady

/-! Recover a fourth power and a square from any one known prime.
Each choice of known prime leaves a two-variable polynomial transition. -/

namespace SigmaFlint
noncomputable section
open Filter Finset ArithmeticFunction
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped ArithmeticFunction.sigma Nat Classical
open IntermediateField Polynomial
open SigmaPlace (prime_nz)
open SigmaReef (Full)
open SigmaCargo (G liftG one)
open SigmaSail (All)
open SigmaWake (quartic N_pow)

def lin : ℚ[X] := X+1
def quad : ℚ[X] := X^2+X+1
def fourth {F : Type} [CommSemiring F] (z : F) := z^4+z^3+z^2+z+1

lemma poly_lin : 0<lin.natDegree ∧ lin.Separable ∧ lin.coeff 0≠0 := by
  have d : lin.natDegree=1 := by unfold lin;compute_degree!
  refine ⟨by omega,?_,by simp [lin]⟩
  have h : (X^2-1 : ℚ[X]).Separable := X_pow_sub_one_separable_iff.mpr (by norm_num)
  exact h.of_dvd ⟨X-1,by unfold lin;ring⟩

lemma poly_quad : 0<quad.natDegree ∧ quad.Separable ∧ quad.coeff 0≠0 := by
  have d : quad.natDegree=2 := by unfold quad;compute_degree!
  refine ⟨by omega,?_,by simp [quad,coeff_X_pow]⟩
  have h : (X^3-1 : ℚ[X]).Separable := X_pow_sub_one_separable_iff.mpr (by norm_num)
  exact h.of_dvd ⟨X-1,by unfold quad;ring⟩

lemma poly_four : 0<quartic.natDegree ∧ quartic.Separable ∧ quartic.coeff 0≠0 := by
  have d : quartic.natDegree=4 := by unfold quartic;compute_degree!
  refine ⟨by omega,?_,by simp [quartic,coeff_X_pow]⟩
  have h : (X^5-1 : ℚ[X]).Separable := X_pow_sub_one_separable_iff.mpr (by norm_num)
  exact h.of_dvd ⟨X-1,by unfold quartic;ring⟩

section
variable {M x Y a q r y b : ℕ}

lemma Mixed.formula (g : Mixed M x Y a q r y b) :
    b*y^2+1=(a+1)*fourth q*G r := by
  have h := (Nat.coprime_primes g.pa g.pq).mpr g.aq
  have j := (Nat.coprime_primes g.pa g.pr).mpr g.ar
  have k := (Nat.coprime_primes g.pq g.pr).mpr g.qr
  rw [←g.output,g.step,g.input,
    isMultiplicative_sigma.map_mul_of_coprime ((j.mul_left (k.pow_left 4)).pow_right 2),
    isMultiplicative_sigma.map_mul_of_coprime (h.pow_right 4),
    SigmaOutcrop.sigma_prime g.pa,sigma_one_apply_prime_pow g.pq,sigma_one_apply_prime_pow g.pr]
  simp only [sum_range_succ,sum_range_zero,fourth,G]
  ring

lemma Mixed.caps (g : Mixed M x Y a q r y b) (h : 5≤M) :
    (M≤r*q^2 ∧ r*q^2≤M^9 ∧ 0<a+1 ∧ a+1≤M^9) ∧
    (M≤a*r^2 ∧ a*r^2≤M^9 ∧ 0<fourth q ∧ fourth q≤M^9) ∧
    (M≤a*q^4 ∧ a*q^4≤M^9 ∧ 0<G r ∧ G r≤M^9) := by
  have pa := g.pa.pos
  have pq := g.pq.pos
  have pr := g.pr.pos
  have la := g.la
  have lq := g.lq
  have ha := Nat.le_mul_of_pos_right a (pow_pos pq 4)
  have c : a*q^4*r^2≤M^9 := g.input ▸ g.cap
  have d := (Nat.le_mul_of_pos_right _ (pow_pos pr 2)).trans c
  have f : fourth q≤5*q^4 := by
    have p₁ := Nat.le_self_pow (by decide : 4≠0) q
    have p₂ := Nat.pow_le_pow_right pq (by decide : 2≤4)
    have p₃ := Nat.pow_le_pow_right pq (by decide : 3≤4)
    unfold fourth
    omega
  have e : G r≤3*r^2 := by
    have p₁ := Nat.le_self_pow (by decide : 2≠0) r
    unfold G
    omega
  refine ⟨⟨g.lr.le.trans (Nat.le_mul_of_pos_right _ (pow_pos pq 2)),?_,by omega,?_⟩,
    ⟨la.le.trans (Nat.le_mul_of_pos_right _ (pow_pos pr 2)),(Nat.mul_le_mul_right _ ha).trans c,
      by unfold fourth;positivity,f.trans ((Nat.mul_le_mul_right _ (by omega : 5≤a)).trans d)⟩,
    ⟨la.le.trans ha,d,by unfold G;positivity,?_⟩⟩
  · have s : (r*q^2)^2=q^4*r^2 := by ring
    refine (Nat.le_self_pow (by decide : 2≠0) _).trans ?_
    rw [s]
    exact (Nat.le_mul_of_pos_left _ pa).trans ((mul_assoc a _ _).symm.le.trans c)
  · have w := Nat.le_self_pow (by decide : 4≠0) q
    exact (show a+1≤a*2 by omega).trans ((Nat.mul_le_mul_left a (by omega : 2≤q^4)).trans d)
  exact e.trans ((Nat.mul_le_mul_right _ (by omega : 3≤a*q^4)).trans c)

end

variable {u : Ultrafilter ℕ} {M x Y a q r y b : ℕ → ℕ}
variable {E : IntermediateField ℚ (U u)}

lemma lift_fourth (u : Ultrafilter ℕ) (q : ℕ → ℕ) :
    N u (fun i => fourth (q i))=fourth (N u q) := by
  unfold fourth
  rw [N_add,N_add,N_add,N_add,N_pow,N_pow,N_pow,one]

lemma mixed_formula (g : ∀ᶠ i in u,Mixed (M i) (x i) (Y i) (a i) (q i) (r i) (y i) (b i)) :
    (N u a+1)*fourth (N u q)*G (N u r)-1=N u b*N u y^2 := by
  have w := N_eq (g.mono fun _ t => t.formula)
  rw [N_add,N_mul,N_pow,one,N_mul,N_mul,N_add,one,lift_fourth,liftG] at w
  exact sub_eq_iff_eq_add.mpr w.symm

lemma by_a (l : Tendsto M u atTop)
    (g : ∀ᶠ i in u,Mixed (M i) (x i) (Y i) (a i) (q i) (r i) (y i) (b i)) :
    Transition u M 9 2 quad quartic q r (fun i => a i+1) y b := by
  obtain ⟨d,s,c⟩ := poly_quad
  obtain ⟨e,t,f⟩ := poly_four
  refine ⟨by decide,d,e,s,t,c,f,?_,?_,?_,g.mono fun _ h => h.py,g.mono fun _ h => h.high,
    g.mono fun _ h => h.pos,?_⟩
  · exact g.mono fun _ h => ⟨h.pq.pos,h.pr.pos,(Nat.coprime_primes h.pq h.pr).mpr h.qr⟩
  · filter_upwards [l.eventually (eventually_ge_atTop 2),g] with i m h
    exact h.pq.coprime_iff_not_dvd.mpr fun j =>
      (m.trans_lt h.lq).not_ge (Nat.le_of_dvd (by decide) j)
  · filter_upwards [l.eventually (eventually_ge_atTop 5),g] with i m h
    exact (h.caps m).1
  rw [N_add,one,mul_right_comm]
  simpa only [quad,quartic,map_add,map_pow,aeval_X,map_one,fourth,G] using mixed_formula g

lemma by_q (l : Tendsto M u atTop)
    (g : ∀ᶠ i in u,Mixed (M i) (x i) (Y i) (a i) (q i) (r i) (y i) (b i)) :
    Transition u M 9 2 lin quad r a (fun i => fourth (q i)) y b := by
  obtain ⟨d,s,c⟩ := poly_lin
  obtain ⟨e,t,f⟩ := poly_quad
  refine ⟨by decide,d,e,s,t,c,f,?_,?_,?_,g.mono fun _ h => h.py,g.mono fun _ h => h.high,
    g.mono fun _ h => h.pos,?_⟩
  · exact g.mono fun _ h => ⟨h.pr.pos,h.pa.pos,(Nat.coprime_primes h.pr h.pa).mpr h.ar.symm⟩
  · filter_upwards [l.eventually (eventually_ge_atTop 2),g] with i m h
    exact h.pr.coprime_iff_not_dvd.mpr fun j =>
      (m.trans_lt h.lr).not_ge (Nat.le_of_dvd (by decide) j)
  · filter_upwards [l.eventually (eventually_ge_atTop 5),g] with i m h
    exact (h.caps m).2.1
  rw [lift_fourth,mul_comm (fourth (N u q)) (aeval (N u a) lin)]
  simpa only [lin,quad,map_add,map_pow,aeval_X,map_one,G] using mixed_formula g

lemma by_r (l : Tendsto M u atTop)
    (g : ∀ᶠ i in u,Mixed (M i) (x i) (Y i) (a i) (q i) (r i) (y i) (b i)) :
    Transition u M 9 4 lin quartic q a (fun i => G (r i)) y b := by
  obtain ⟨d,s,c⟩ := poly_lin
  obtain ⟨e,t,f⟩ := poly_four
  refine ⟨by decide,d,e,s,t,c,f,?_,?_,?_,g.mono fun _ h => h.py,g.mono fun _ h => h.high,
    g.mono fun _ h => h.pos,?_⟩
  · exact g.mono fun _ h => ⟨h.pq.pos,h.pa.pos,(Nat.coprime_primes h.pq h.pa).mpr h.aq.symm⟩
  · filter_upwards [l.eventually (eventually_ge_atTop 4),g] with i m h
    exact h.pq.coprime_iff_not_dvd.mpr fun j =>
      (m.trans_lt h.lq).not_ge (Nat.le_of_dvd (by decide) j)
  · filter_upwards [l.eventually (eventually_ge_atTop 5),g] with i m h
    exact (h.caps m).2.2
  rw [liftG,mul_assoc,mul_comm (G (N u r))]
  simpa only [lin,quartic,map_add,map_pow,aeval_X,map_one,fourth] using mixed_formula g

lemma recover (ready : Ready) (l : Tendsto M u atTop)
    (g : ∀ᶠ i in u,Mixed (M i) (x i) (Y i) (a i) (q i) (r i) (y i) (b i))
    (h : ¬Full l E) (p : N u x∈E.acl)
    (known : N u a∈E.acl ∨ N u q∈E.acl ∨ N u r∈E.acl) :
    N u a∈E.acl ∧ N u q∈E.acl ∧ N u r∈E.acl ∧ N u Y∈E.acl := by
  rw [N_eq (g.mono fun _ t => t.input),N_mul,N_mul,N_pow,N_pow] at p
  rw [N_eq (g.mono fun _ t => t.output),N_mul,N_pow]
  rcases known with ha|hq|hr
  · have t := by_a l g
    have c : N u (fun i => a i+1)∈E.acl := by
      rw [N_add,one]
      exact add_mem ha (one_mem _)
    have n : N u a≠0 := prime_nz (g.mono fun _ e => e.pa)
    have v := E.acl.div_mem p ha
    rw [mul_assoc,mul_div_cancel_left₀ _ n] at v
    have w : (N u r*N u q^2)^2∈E.acl := by
      rw [show (N u r*N u q^2)^2=N u q^4*N u r^2 by ring]
      exact v
    have j : N u r*N u q^2∈E.acl :=
      mem_acl.mpr (IsAlgebraic.of_pow (by decide : 0<2) (mem_acl.mp w))
    obtain ⟨d,f,b₀⟩ := t.forward l (ready t l) h c j
    exact ⟨ha,f,d,b₀⟩
  · have t := by_q l g
    have c : N u (fun i => fourth (q i))∈E.acl := by
      rw [lift_fourth,fourth]
      exact add_mem (add_mem (add_mem (add_mem (pow_mem hq _) (pow_mem hq _))
        (pow_mem hq _)) hq) (one_mem _)
    have n : N u q≠0 := prime_nz (g.mono fun _ e => e.pq)
    have v := E.acl.div_mem p (pow_mem hq 4)
    rw [mul_right_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ n)] at v
    obtain ⟨d,f,b₀⟩ := t.forward l (ready t l) h c v
    exact ⟨d,hq,f,b₀⟩
  have t := by_r l g
  have c : N u (fun i => G (r i))∈E.acl := by
    rw [liftG,G]
    exact add_mem (add_mem (pow_mem hr _) hr) (one_mem _)
  have n : N u r≠0 := prime_nz (g.mono fun _ e => e.pr)
  have v := E.acl.div_mem p (pow_mem hr 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ n)] at v
  obtain ⟨d,f,b₀⟩ := t.forward l (ready t l) h c v
  exact ⟨d,f,hr,b₀⟩

lemma mixed_all (g : ∀ᶠ i in u,Mixed (M i) (x i) (Y i) (a i) (q i) (r i) (y i) (b i))
    (ha : N u a∈E) (hq : N u q∈E) (hr : N u r∈E) : All u E x := by
  have da := All.single ha (g.mono fun _ t => .inr t.pa)
  have dq := All.single hq (g.mono fun _ t => .inr t.pq)
  have dr := All.single hr (g.mono fun _ t => .inr t.pr)
  have w := (da.mul (SigmaOutcrop.all_pow (k:=4) dq)).mul (SigmaOutcrop.all_pow (k:=2) dr)
  intro z d
  exact w z ((d.and g).mono fun _ t => by simpa only [t.2.input] using t.1)

theorem mixed (ready : Ready) (l : Tendsto M u atTop)
    (g : ∀ᶠ i in u,Mixed (M i) (x i) (Y i) (a i) (q i) (r i) (y i) (b i))
    (h : ¬Full l E) (p : N u x∈E.acl)
    (known : N u a∈E.acl ∨ N u q∈E.acl ∨ N u r∈E.acl) :
    N u a∈E.acl ∧ N u q∈E.acl ∧ N u r∈E.acl ∧ N u Y∈E.acl ∧ All u E.acl x := by
  obtain ⟨ha,hq,hr,o⟩ := recover ready l g h p known
  exact ⟨ha,hq,hr,o,mixed_all g ha hq hr⟩

#print axioms lin
#print axioms quad
#print axioms fourth
#print axioms poly_lin
#print axioms poly_quad
#print axioms poly_four
#print axioms Mixed.formula
#print axioms Mixed.caps
#print axioms lift_fourth
#print axioms mixed_formula
#print axioms by_a
#print axioms by_q
#print axioms by_r
#print axioms recover
#print axioms mixed_all
#print axioms mixed

end
end SigmaFlint

