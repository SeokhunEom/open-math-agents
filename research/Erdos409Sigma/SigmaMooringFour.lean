import SigmaMooringFree

/-! A row with three distinct squared primes. Allow a known variable
prefactor in the output equation, so the same test remains available
after accounting for other known prime factors. -/

namespace SigmaMooring
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaCargo (G liftG one)
open SigmaReef (Credit Full Single Double)
open SigmaPlace (prime_nz)
open IntermediateField
variable {u : Ultrafilter ℕ} {M a q r s c y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {E F : IntermediateField ℚ (U u)} {w : ℕ} {ε : ℝ}

structure Four (w M a q r s c y b : ℕ) : Prop where
  pa : a.Prime
  pq : q.Prime
  pr : r.Prime
  ps : s.Prime
  py : y.Prime
  cp : 0<c
  bp : 0<b
  aq : a≠q
  ar : a≠r
  as₀ : a≠s
  qr : q≠r
  qs : q≠s
  rs : r≠s
  lq : M<q
  lr : M<r
  ls : M<s
  high : M<y
  cap : b*y^2+1≤M^w
  eq : b*y^2+1=c*(a+1)*G q*G r*G s

def Rows (u : Ultrafilter ℕ) (w : ℕ) (M a q r s c y b : ℕ → ℕ) :=
  ∀ᶠ i in u,Four w (M i) (a i) (q i) (r i) (s i) (c i) (y i) (b i)

def input (u : Ultrafilter ℕ) (a q r s : ℕ → ℕ) :=
  N u a*(N u q*N u r*N u s)^2

def Recovered (E : IntermediateField ℚ (U u)) (a q r s y b : ℕ → ℕ) :=
  N u a∈E.acl ∧ N u q∈E.acl ∧ N u r∈E.acl ∧ N u s∈E.acl ∧ N u b*N u y^2∈E.acl

section
variable {m A Q R S C Y B : ℕ}

lemma Four.swap (h : Four w m A Q R S C Y B) : Four w m A R Q S C Y B :=
  ⟨h.pa,h.pr,h.pq,h.ps,h.py,h.cp,h.bp,h.ar,h.aq,h.as₀,h.qr.symm,h.rs,h.qs,
    h.lr,h.lq,h.ls,h.high,h.cap,by rw [h.eq,mul_right_comm _ (G Q) (G R)]⟩

lemma Four.back (h : Four w m A Q R S C Y B) : Four w m A Q S R C Y B :=
  ⟨h.pa,h.pq,h.ps,h.pr,h.py,h.cp,h.bp,h.aq,h.as₀,h.ar,h.qs,h.qr,h.rs.symm,
    h.lq,h.ls,h.lr,h.high,h.cap,by rw [h.eq,mul_right_comm _ (G R) (G S)]⟩

lemma square_le_G (q : ℕ) : q^2≤G q := by unfold G;omega

lemma Four.one (h : Four w m A Q R S C Y B) (d : 3*(2*w)+1≤ m) (e : 256≤ m) :
    SigmaCargo.Cell w m S A (C*G Q*G R) Y B := by
  refine ⟨d,e,h.ps,h.pa,h.py,h.bp,h.as₀.symm,h.ls,h.high,by
    have := h.cp
    unfold G
    positivity,?_,?_⟩
  · refine le_trans ?_ h.cap
    rw [h.eq]
    calc
      _ = C*A*G Q*G R*S^2 := by ring
      _ ≤ C*(A+1)*G Q*G R*G S := by gcongr;exact Nat.le_succ _;exact square_le_G _
  rw [h.eq]
  unfold G
  ring

lemma Four.two (h : Four w m A Q R S C Y B) (d : 3*(2*w)+1≤ m) (e : 256≤ m)
    (z : R<S) : SigmaDuet.Cell w m R S (C*(A+1)*G Q) Y B := by
  refine ⟨d,e,h.pr,h.ps,h.py,h.bp,z,h.lr,h.high,by
    have := h.cp
    unfold G
    positivity,?_,h.eq⟩
  refine le_trans ?_ h.cap
  rw [h.eq,mul_pow,←mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (square_le_G _)) (square_le_G _)

end

lemma Rows.swap (h : Rows u w M a q r s c y b) : Rows u w M a r q s c y b :=
  Filter.Eventually.mono h fun _ e => e.swap

lemma Rows.back (h : Rows u w M a q r s c y b) : Rows u w M a q s r c y b :=
  Filter.Eventually.mono h fun _ e => e.back

lemma Rows.eq (h : Rows u w M a q r s c y b) :
    N u b*N u y^2+1=N u c*(N u a+1)*G (N u q)*G (N u r)*G (N u s) := by
  have e := N_eq (Filter.Eventually.mono h fun _ j => j.eq)
  simpa only [N_add,N_mul,SigmaWake.N_pow,one,liftG] using e

lemma known_G (p : N u q∈E.acl) : G (N u q)∈E.acl :=
  add_mem (add_mem (pow_mem p _) p) (one_mem _)

lemma Rows.recover (h : Rows u w M a q r s c y b) (v : N u c∈E.acl)
    (i : N u a∈E.acl) (j : N u q∈E.acl) (k : N u r∈E.acl) (z : N u s∈E.acl) :
    Recovered E a q r s y b := by
  refine ⟨i,j,k,z,?_⟩
  rw [←add_sub_cancel_right (N u b*N u y^2) 1,h.eq]
  exact sub_mem (mul_mem (mul_mem (mul_mem (mul_mem v (add_mem i (one_mem _)))
    (known_G j)) (known_G k)) (known_G z)) (one_mem _)

theorem Rows.linear (h : Rows u w M a q r s c y b) (g : ¬Full l E)
    (v : N u c∈E.acl) (z : input u a q r s∈E.acl)
    (i : N u q∈E.acl) (j : N u r∈E.acl) : Recovered E a q r s y b := by
  have q₀ : N u q≠0 := prime_nz (Filter.Eventually.mono h fun _ k => k.pq)
  have r₀ : N u r≠0 := prime_nz (Filter.Eventually.mono h fun _ k => k.pr)
  have s₀ : N u s≠0 := prime_nz (Filter.Eventually.mono h fun _ k => k.ps)
  have w₀ : N u a*N u s^2∈E.acl := by
    have t := E.acl.div_mem z (pow_mem (mul_mem i j) 2)
    rwa [input,mul_comm (_*N u r) (N u s),mul_pow,←mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (mul_ne_zero q₀ r₀))] at t
  have w₁ : N u s∈E.acl := by
    by_contra x
    let d := fun i => c i*G (q i)*G (r i)
    have m : Single u w M s a d y b := by
      filter_upwards [h,l.eventually (eventually_ge_atTop (3*(2*w)+1)),
        l.eventually (eventually_ge_atTop 256)] with i k t e
      exact k.one t e
    apply g (SigmaReef.single l m w₀ _ x)
    unfold d
    rw [N_mul,N_mul,liftG,liftG]
    exact mul_mem (mul_mem v (known_G i)) (known_G j)
  have t := E.acl.div_mem w₀ (pow_mem w₁ 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ s₀)] at t
  exact h.recover v t i j w₁

lemma Rows.lower (h : Rows u w M a q r s c y b) (g : ¬Full l E)
    (v : N u c∈E.acl) (i : N u a∈E.acl) (j : N u q∈E.acl)
    (e : N u r*N u s∈E.acl) (d : ∀ᶠ i in u,r i<s i) : N u r∈E.acl ∧ N u s∈E.acl := by
  have p : N u r∈E.acl := by
    by_contra x
    let f := fun i => c i*(a i+1)*G (q i)
    have m : Double u w M r s f y b := by
      filter_upwards [h,l.eventually (eventually_ge_atTop (3*(2*w)+1)),
        l.eventually (eventually_ge_atTop 256),d] with i k t e h₀
      exact k.two t e h₀
    apply g (SigmaReef.double l m e _ x)
    unfold f
    rw [N_mul,N_mul,N_add,one,liftG]
    exact mul_mem (mul_mem v (add_mem i (one_mem _))) (known_G j)
  have t := E.acl.div_mem e p
  have r₀ : N u r≠0 := prime_nz (Filter.Eventually.mono h fun _ k => k.pr)
  rw [mul_div_cancel_left₀ _ r₀] at t
  exact ⟨p,t⟩

theorem Rows.paired (h : Rows u w M a q r s c y b) (g : ¬Full l E)
    (v : N u c∈E.acl) (z : input u a q r s∈E.acl)
    (i : N u a∈E.acl) (j : N u q∈E.acl) : Recovered E a q r s y b := by
  have a₀ : N u a≠0 := prime_nz (Filter.Eventually.mono h fun _ k => k.pa)
  have q₀ : N u q≠0 := prime_nz (Filter.Eventually.mono h fun _ k => k.pq)
  have t := E.acl.div_mem z i
  rw [input,mul_div_cancel_left₀ _ a₀] at t
  have k := E.acl.div_mem (mem_acl.mpr
    (IsAlgebraic.of_pow (by decide : 0<2) (mem_acl.mp t))) j
  rw [mul_assoc,mul_div_cancel_left₀ _ q₀] at k
  by_cases d : ∀ᶠ i in u,r i<s i
  · obtain ⟨f,b⟩ := h.lower g v i j k d
    exact h.recover v i j f b
  have e : ∀ᶠ i in u,s i<r i := by
    filter_upwards [h,Ultrafilter.eventually_not.mpr d] with i k n
    exact lt_of_le_of_ne (not_lt.mp n) k.rs.symm
  rw [mul_comm] at k
  obtain ⟨f,b⟩ := h.back.lower g v i j k e
  exact h.recover v i j b f

def Two (E : IntermediateField ℚ (U u)) (a q r s : ℕ → ℕ) :=
  (N u a∈E.acl ∧ (N u q∈E.acl ∨ N u r∈E.acl ∨ N u s∈E.acl)) ∨
  (N u q∈E.acl ∧ N u r∈E.acl) ∨ (N u q∈E.acl ∧ N u s∈E.acl) ∨
  (N u r∈E.acl ∧ N u s∈E.acl)

lemma input_swap : input u a r q s=input u a q r s := by
  rw [input,input,mul_comm (N u r) (N u q)]

lemma input_back : input u a q s r=input u a q r s := by
  rw [input,input,mul_right_comm]

lemma Recovered.swap (k : Recovered E a q r s y b) : Recovered E a r q s y b :=
  ⟨k.1,k.2.2.1,k.2.1,k.2.2.2⟩

lemma Recovered.back (k : Recovered E a q r s y b) : Recovered E a q s r y b :=
  ⟨k.1,k.2.1,k.2.2.2.1,k.2.2.1,k.2.2.2.2⟩

theorem Rows.closed (h : Rows u w M a q r s c y b) (g : ¬Full l E)
    (v : N u c∈E.acl) (z : input u a q r s∈E.acl)
    (k : Two E a q r s) : Recovered E a q r s y b := by
  rcases k with ⟨i,j|j|j⟩|⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact h.paired g v z i j
  · exact (h.swap.paired g v (by rwa [input_swap]) i j).swap
  · exact (h.back.swap.paired g v (by rwa [input_swap,input_back]) i j).swap.back
  · exact h.linear g v z i j
  · exact (h.back.linear g v (by rwa [input_back]) i j).back
  exact (h.swap.back.linear g v (by rwa [input_back,input_swap]) i j).back.swap

theorem Rows.closed_one (h : Rows u w M a q r s (fun _ => 1) y b) (g : ¬Full l E)
    (z : input u a q r s∈E.acl) (k : Two E a q r s) :
    Recovered E a q r s y b :=
  h.closed g (by rw [one];exact one_mem _) z k

#print axioms Four.swap
#print axioms Four.back
#print axioms square_le_G
#print axioms Four.one
#print axioms Four.two
#print axioms Rows.swap
#print axioms Rows.back
#print axioms Rows.eq
#print axioms known_G
#print axioms Rows.recover
#print axioms Rows.linear
#print axioms Rows.lower
#print axioms Rows.paired
#print axioms input_swap
#print axioms input_back
#print axioms Recovered.swap
#print axioms Recovered.back
#print axioms Rows.closed
#print axioms Rows.closed_one

end
end SigmaMooring
