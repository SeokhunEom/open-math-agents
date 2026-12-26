import SigmaRoadsteadData

/-! Record the ranges, relative algebraic independence below three halves
and logarithmic sizes of the primes selected from a sample. -/

namespace SigmaRoadstead
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaMarsh (Sample)
open SigmaFrith (Rare)
open SigmaCoast (Cross)
variable {u v : Ultrafilter ℕ} {M V X a q r H K x p π m y b : ℕ → ℕ}
variable {l : Tendsto M u atTop} {d : ℕ}

lemma prime_ranges {A Q R B : ℕ} (v : 1<B) (h : B<A) (w : B<Q) (k : B<R)
    (z : A*(Q*R)^2≤B^7) : A<B^6 ∧ Q<B^6 ∧ R<B^6 := by
  have f (i j : ℕ) (e : B*B≤ j) (c : i*j≤B^7) : i<B^6 := by
    by_contra! t
    have g := (Nat.mul_le_mul t e).trans c
    rw [←pow_two,←pow_add] at g
    exact g.not_gt (Nat.pow_lt_pow_right v (by decide))
  have t := (Nat.mul_le_mul_left A (Nat.le_self_pow (by decide : (2:ℕ)≠0) (Q*R))).trans z
  exact ⟨f _ _ (Nat.mul_le_mul w.le k.le) t,
    f _ _ (Nat.mul_le_mul h.le k.le) (by rwa [mul_left_comm]),
    f _ _ (Nat.mul_le_mul h.le w.le) (by rwa [mul_left_comm,mul_comm R Q])⟩

lemma ranges (l : Tendsto M u atTop) (s : Rare u x M p a q r y b) :
    (∀ᶠ i in u,M i≤ a i ∧ a i<M i^6) ∧ (∀ᶠ i in u,M i≤ q i ∧ q i<M i^6) ∧
      (∀ᶠ i in u,M i≤ r i ∧ r i<M i^6) := by
  have k : ∀ᶠ i in u,a i<M i^6 ∧ q i<M i^6 ∧ r i<M i^6 := by
    filter_upwards [l.eventually (eventually_gt_atTop 1),s.split,s.input,s.cap] with i h t e c
    exact prime_ranges h t.2.1 t.1.low t.1.lowq (e ▸ c)
  exact ⟨(s.split.and k).mono fun _ j => ⟨j.1.2.1.le,j.2.1⟩,
    (s.split.and k).mono fun _ j => ⟨j.1.1.low.le,j.2.2.1⟩,
    (s.split.and k).mono fun _ j => ⟨j.1.1.lowq.le,j.2.2.2⟩⟩

theorem polynomial : SigmaBeach.PolynomialRange (3/2) := by
  intro u V q x l
  exact SigmaShoalFlow.represent

theorem clean (s : Sample u x V H K p) (e : Cross u v V M π m) {L : Tendsto M v atTop}
    (z : Rare v x M (fun i => p (π i)+m i) a q r y b) (t : 0< d)
    (cap : ∀ᶠ i in v,x (p (π i)+m i)^(2*d)≤ M i^(14*d-1)) :
    Clean L (fun i => x (p (π i)+m i)) a q r := by
  obtain ⟨pa,pq,pr⟩ := ranges L z
  refine ⟨z.spread,?_,log_cap L t (.of_forall fun _ => Nat.zero_lt_one.trans (s.chain.gt _)) cap,
    pa,pq,pr,SigmaTarn.projected polynomial (by norm_num) s e pq,
    SigmaTarn.projected polynomial (by norm_num) s e pr⟩
  exact (N_eq z.input).trans (by rw [N_mul,SigmaWake.N_pow,N_mul];rfl)

theorem Clean.flip (z : Clean l X a q r) : Clean l X a r q := by
  refine ⟨z.broad,?_,z.hi,z.pa,z.pr,z.pq,z.sr,z.sq⟩
  simpa only [SigmaContact.source,mul_comm (N u q) (N u r)] using z.eq

lemma prime_price (l : Tendsto M u atTop) (p : ∀ᶠ i in u,M i≤ q i ∧ q i<M i^6) :
    SigmaCape.Price l (N u q) :=
  SigmaCape.price l (SigmaDouble.nat_small (k:=6) l (p.mono fun _ i => i.2.le))
    (p.mono fun _ i => i.1)

lemma Clean.sum (z : Clean l X a q r) :
    SigmaChestnut.level M (N u a)+2*(SigmaChestnut.level M (N u q)+
      SigmaChestnut.level M (N u r))<7 := by
  have h := z.hi
  rwa [z.eq,SigmaCape.account (prime_price l z.pa) (prime_price l z.pq) (prime_price l z.pr)] at h

theorem Clean.cq (z : Clean l X a q r) : SigmaChestnut.level M (N u q)<2 := by
  linarith only [z.sum,(prime_price l z.pa).large,(prime_price l z.pr).large]

theorem Clean.cr (z : Clean l X a q r) : SigmaChestnut.level M (N u r)<2 :=
  z.flip.cq

theorem Clean.either (z : Clean l X a q r) :
    SigmaChestnut.level M (N u q)<3/2 ∨ SigmaChestnut.level M (N u r)<3/2 := by
  by_contra! h
  linarith only [z.sum,(prime_price l z.pa).large,h.1,h.2]

theorem Clean.outside (z : Clean l X a q r) :
    N u X∉SigmaDune.base l q ∨ N u X∉SigmaDune.base l r :=
  z.either.imp z.sq z.sr

#print axioms prime_ranges
#print axioms ranges
#print axioms polynomial
#print axioms clean
#print axioms Clean.flip
#print axioms prime_price
#print axioms Clean.sum
#print axioms Clean.cq
#print axioms Clean.cr
#print axioms Clean.either
#print axioms Clean.outside

end
end SigmaRoadstead
