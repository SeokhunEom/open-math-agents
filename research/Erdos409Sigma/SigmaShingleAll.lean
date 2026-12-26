import SigmaCreekAll
import SigmaBreakerAll

/-! Propagation from a polynomial input over a broad argument of exponent below two.
Single-prime and fourth-power rows yield unit credit if an input escapes.
For three primes, the polynomial square-factor argument recovers the remaining
prime and reduces the two squared factors to a unit-credit transition. -/

namespace SigmaShingle
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open IntermediateField hiding normal
open SigmaTables (constantField)
open SigmaReef (Triples Single Double Fits)
open SigmaQuota (enters)
open SigmaCargo (normal normal_swap one)
open SigmaDune (base below relax acl_base)
open SigmaSail (All)
open SigmaFrith (Row Possible)
open SigmaWalnut (Stock)
open SigmaChestnut (level)
open SigmaPlace (prime_nz)
open Polynomial
variable {u : Ultrafilter ℕ} {M t x a c q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {w : ℕ}

lemma closed (s : Stock l t) (d₀ : level M (N u t)<2)
    (p : ∀ᶠ i in u,0< q i) (b : ∀ᶠ i in u,q i< M i^6) :
    ¬SigmaReef.Credit l (base l t) (N u q) 1 :=
  SigmaBreaker.closed_of s (by linarith only [d₀]) p b

theorem split (s : Stock l t) (d₀ : level M (N u t)<2) (h : Fits u w M x a c y b)
    (bound : ∀ᶠ i in u,x i≤ M i^w)
    (p : N u a*N u x∈base l t) (j : N u c∈base l t)
    (r : ∀ᶠ i in u,x i< M i^6) (k : ∀ᶠ i in u,M i< y i) :
    N u x∈base l t := by
  by_contra f
  exact closed s d₀ (q:=x) (h.mono fun _ e => e.px.pos) r
    (SigmaReef.credit l h (le_acl _ p) (le_acl _ j) (by rwa [acl_base]) bound
      zero_le_one (SigmaReef.high l k))

theorem single (s : Stock l t) (d₀ : level M (N u t)<2) (h : Single u 8 M x a c y b)
    (p : N u a*N u x^2∈base l t) (j : N u c∈base l t) :
    N u x∈base l t ∧ N u a∈base l t := by
  have d : Fits u 8 M x (fun i => a i*x i) c y b :=
    h.mono fun _ k => SigmaAccord.single k.row k.pa.one_lt
  have r : ∀ᶠ i in u,x i< M i^6 := by
    filter_upwards [h] with i e
    exact below (show 1<M i by have := e.level;omega) ((Nat.le_mul_of_pos_left _ e.ap).trans
      ((Nat.le_mul_of_pos_left _ e.cp).trans e.cap))
  have m := split s d₀ d (relax l r) (by rwa [N_mul,mul_assoc,←sq]) j r
    (h.mono fun _ e => e.high)
  have z := (base l t).div_mem p (pow_mem m 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (show N u x≠0 from prime_nz (h.mono fun _ e => e.px)))] at z
  exact ⟨m,z⟩

theorem double (s : Stock l t) (d₀ : level M (N u t)<2) (h : Double u 8 M x a c y b)
    (p : N u x*N u a∈base l t) (j : N u c∈base l t) :
    N u x∈base l t ∧ N u a∈base l t := by
  have d : Fits u 8 M x a c y b := h.mono fun _ k => SigmaAccord.paired k
  have r : ∀ᶠ i in u,x i< M i^6 := by
    filter_upwards [h] with i e
    exact below (show 1<M i by have := e.level;omega)
      ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ e.ap) 2).trans
        ((Nat.le_mul_of_pos_left _ e.cp).trans e.cap))
  have m := split s d₀ d (relax l r) (by rwa [mul_comm]) j r (h.mono fun _ e => e.high)
  have z := (base l t).div_mem p m
  rw [mul_div_cancel_left₀ _ (show N u x≠0 from prime_nz (h.mono fun _ e => e.px))] at z
  exact ⟨m,z⟩

lemma left (s : Stock l t) (d₀ : level M (N u t)<2) (g : Triples u 8 M x a q y b)
    (h : normal u x a q∈base l t) (e : N u q∈base l t) :
    N u x∈base l t ∧ N u a∈base l t := by
  have n : N u q≠0 := prime_nz (g.mono fun _ p => p.pq)
  have m := (base l t).div_mem h (pow_mem e 2)
  rw [normal,mul_pow,←mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ n)] at m
  have d : N u (fun i => SigmaCargo.G (q i))∈base l t := by
    rw [SigmaCargo.liftG,SigmaCargo.G]
    exact add_mem (add_mem (pow_mem e _) e) (one_mem _)
  exact single s d₀ (y:=y) (b:=b) (g.mono fun _ p => p.cell) m d

lemma low (s : Stock l t) (d₀ : level M (N u t)<2) (g : Triples u 8 M x a q y b)
    (h : normal u x a q∈base l t) (e : N u a∈base l t)
    (d : ∀ᶠ i in u,x i< q i) : N u x∈base l t ∧ N u q∈base l t := by
  have v := SigmaReef.product g (le_acl _ h) (le_acl _ e)
  rw [acl_base] at v
  have m : N u (fun i => a i+1)∈base l t := by
    rw [N_add,one]
    exact add_mem e (one_mem _)
  exact double s d₀ (y:=y) (b:=b)
    ((g.and d).mono fun _ k => SigmaAccord.convert_cell k.1 k.2) v m

theorem paired (s : Stock l t) (d₀ : level M (N u t)<2) (g : Triples u 8 M x a q y b)
    (h : normal u x a q∈base l t) (e : N u a∈base l t) :
    N u x∈base l t ∧ N u q∈base l t := by
  by_cases d : ∀ᶠ i in u,x i< q i
  · exact low s d₀ g h e d
  have r := Ultrafilter.eventually_not.mpr d
  rw [normal_swap] at h
  exact (low s d₀ g.swap h e ((g.and r).mono fun _ p =>
    lt_of_le_of_ne (not_lt.mp p.2) p.1.qx)).symm

theorem powers {k : ℕ} {P : Polynomial ℚ} (s : Stock l t) (d₀ : level M (N u t)<2)
    (g : SigmaWake.Transition u M 8 k P q a y b) (j : 2≤ k)
    (x : N u a*N u q^k∈base l t) :
    N u a∈base l t ∧ N u q∈base l t ∧ N u b*N u y^2∈base l t := by
  have m : ∀ᶠ i in u,q i< M i^6 := by
    filter_upwards [g.cap,g.cop,l.eventually (eventually_gt_atTop 1)] with i p h e
    exact below e ((Nat.pow_le_pow_right h.1 j).trans
      ((Nat.le_mul_of_pos_left _ h.2.1).trans p.2))
  have r : N u q∈base l t := by
    by_contra v
    obtain ⟨D,f,z⟩ := SigmaReef.locate (E:=base l t) (z:=N u q) (by rwa [acl_base])
    obtain ⟨i,d⟩ := g.fixed (le_acl _ x) f
    exact closed s d₀ (q:=q) (g.cop.mono fun _ r => r.1) m
      ⟨(g.sizes l).1,g.qnz,zero_le_one,D,f,z,g.earns l i (enters _ _) d z⟩
  have u₀ := (base l t).div_mem x (pow_mem r k)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ g.qnz)] at u₀
  exact ⟨u₀,r,g.out u₀ r⟩

theorem triple (s : Stock l t) (d₀ : level M (N u t)<2)
    (p : Triples u 8 M q a r y b) (h : normal u q a r∈base l t)
    (f : ∃ f : Polynomial (constantField l),aeval (N u t) f=normal u q a r) :
    N u a∈base l t ∧ N u q∈base l t ∧ N u r∈base l t ∧ N u b*N u y^2∈base l t := by
  have a₁ : N u a∈base l t := by
    by_contra n
    have q₀ : N u q∉base l t := fun e => n (left s d₀ p.swap ((normal_swap u q a r) ▸ h) e).2
    have r₀ : N u r∉base l t := fun e => n (left s d₀ p h e).2
    obtain ⟨f,e⟩ := f
    exact n (SigmaCreek.capture s d₀ (p.mono fun _ t => t.px) (p.mono fun _ t => t.pq)
      (p.mono fun _ t => t.qx.symm) (SigmaGale.unlisted p q₀) (SigmaGale.unlisted p.swap r₀)
      (p.mono fun _ t => t.low.le) (p.mono fun _ t => t.lowq.le)
      (p.mono fun _ t => t.pa) f e)
  obtain ⟨q₁,r₁⟩ := paired s d₀ p h a₁
  refine ⟨a₁,q₁,r₁,?_⟩
  rw [←(SigmaLagoon.step p).eq,SigmaContact.output,SigmaContact.G,SigmaContact.G]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply pow_mem | apply mul_mem | apply one_mem

theorem process (s : Stock l t) (d₀ : level M (N u t)<2)
    (g : ∀ᶠ i in u,Row (M i) (x i) (c i) (a i) (q i) (r i) (y i) (b i))
    (p : N u x∈base l t)
    (f : ∃ f : Polynomial (constantField l),aeval (N u t) f=N u x) :
    N u a∈base l t ∧ N u q∈base l t ∧ N u r∈base l t ∧ N u c∈base l t := by
  rw [N_eq (g.mono fun _ e => e.output),SigmaRank.eval_state]
  have e : normal u q a r∈base l t := by
    rw [N_eq (g.mono fun _ h => h.input)] at p
    simpa only [normal,sq,N_mul] using p
  rcases Ultrafilter.eventually_or.mp (g.mono fun _ e => e.path) with h|h
  · have m : N u r=1 := (N_eq (S:=fun _ => 1) (h.mono fun _ k => k.1)).trans (one _)
    rw [normal,m,mul_one] at e
    have d : N u (fun _ => 1)∈base l t := by rw [one];exact one_mem _
    have f : Single u 8 M q a (fun _ => 1) y b := h.mono fun _ k => k.2
    obtain ⟨v,h₀⟩ := single s d₀ f e d
    refine ⟨h₀,v,by rw [m];exact one_mem _,?_⟩
    rw [SigmaCargo.advance (L:=id) (V:=M) f,SigmaCargo.out]
    exact sub_mem (mul_mem (mul_mem d (add_mem h₀ (one_mem _)))
      (add_mem (add_mem (pow_mem v _) v) (one_mem _))) (one_mem _)
  rcases Ultrafilter.eventually_or.mp h with v|h
  · rw [N_eq (v.mono fun _ e => e.eq),N_mul,SigmaWake.N_pow] at p
    obtain ⟨a₀,q₀,w⟩ := powers s d₀ (SigmaSail.power v) (by decide) p
    exact ⟨a₀,q₀,by rw [N_eq (v.mono fun _ e => e.double)];exact q₀,w⟩
  have k : Triples u 8 M q a r y b := h.mono fun _ e => e.1
  obtain ⟨f,w⟩ := f
  rw [N_eq (g.mono fun _ h => h.input),N_mul,SigmaWake.N_pow,N_mul] at w
  exact triple s d₀ k e ⟨f,w⟩

theorem forward_of (s : Stock l t) (d₀ : level M (N u t)<2)
    (v : ∀ᶠ i in u,Possible (M i) (x i) (b i))
    (h : N u x∈base l t)
    (f : ∃ f : Polynomial (constantField l),aeval (N u t) f=N u x) :
    All u (base l t) x ∧ N u b∈base l t := by
  unfold Possible at v
  choose! a q r y z g using fun i (e : ∃ t q r y z,Row (M i) (x i) (b i) t q r y z) => e
  have e : ∀ᶠ i in u,Row (M i) (x i) (b i) (a i) (q i) (r i) (y i) (z i) :=
    v.mono fun i k => g i k
  obtain ⟨u',v',w,m⟩ := process s d₀ e h f
  exact ⟨SigmaFrith.all e u' v' w,m⟩

theorem forward (s : Stock l t) (d₀ : level M (N u t)<6/5)
    (v : ∀ᶠ i in u,Possible (M i) (x i) (b i))
    (h : N u x∈base l t)
    (f : ∃ f : Polynomial (constantField l),aeval (N u t) f=N u x) :
    All u (base l t) x ∧ N u b∈base l t :=
  forward_of s (by linarith only [d₀]) v h f

#print axioms closed
#print axioms split
#print axioms single
#print axioms double
#print axioms left
#print axioms low
#print axioms paired
#print axioms powers
#print axioms triple
#print axioms process
#print axioms forward_of
#print axioms forward

end
end SigmaShingle

