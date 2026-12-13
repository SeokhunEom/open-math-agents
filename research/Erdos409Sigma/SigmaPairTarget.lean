import SigmaProgressionAll

/-! Match the triple target of PR 288062 with its two-observation form.
The target H1 and auxiliary lemmas below are extracted from the reduction.
The only external estimate used to remove its conditional input is list_bound. -/

namespace SigmaPairTarget
open Finset
open scoped Classical

def H1 : Prop :=
  ∃ L d T : ℕ, 2 ≤ L ∧ 0 < d ∧
    ∀ N ≥ T, ∃ U : Finset (ℕ × ℕ × ℕ), U.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∃ i, i+2 ≤ L ∧ (min (q i) (a i),min (q (i+1)) (a (i+1)),min (q (i+2)) (a (i+2))) ∈ U

lemma unique_pair {q a x b : ℕ} (p : q.Prime) (r : a.Prime) (g : x.Prime)
    (w : b*x^2=a*q^2) : x=q ∧ b=a := by
  have v : x^2 ∣ a*q^2 := w ▸ dvd_mul_left _ _
  have e : x ∣ q := by
    have d := g.dvd_mul.mp (dvd_trans (dvd_pow_self x (by decide : 2≠0)) v)
    rcases d with k|k
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq g r).mp k
      rw [pow_two x] at v
      exact g.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left g.pos v)
    exact g.dvd_of_dvd_pow k
  obtain rfl := (Nat.prime_dvd_prime_iff_eq g p).mp e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (pow_pos g.pos 2) w⟩

lemma union_bound {ι : Type} {N d : ℕ} {U : Finset ι}
    (f : ι → Finset (ℕ × ℕ)) (small : U.card^(d+1) ≤ N^d)
    (inv : ∀ z, (f z).card^(2*(d+1)) ≤ N) :
    (U.biUnion f).card^(2*d+1+1) ≤ N^(2*d+1) := by
  rcases U.eq_empty_or_nonempty with e|l
  · simp [e]
  obtain ⟨w,_,h⟩ := exists_mem_eq_sup U l (fun z => (f z).card)
  have r : (U.biUnion f).card ≤ U.card*(f w).card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _z ∈ U, (f w).card := by
        apply sum_le_sum
        intro z t
        exact (le_sup (f:=fun z => (f z).card) t).trans h.le
      _ = _ := by simp
  apply (Nat.pow_le_pow_left r _).trans
  rw [show 2*d+1+1=2*(d+1) by omega,mul_pow]
  have g : U.card^(2*(d+1)) ≤ N^(2*d) := by
    rw [Nat.mul_comm 2 (d+1),Nat.mul_comm 2 d,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left small _
  rw [pow_succ N]
  exact Nat.mul_le_mul g (inv w)

/-- With the stronger inverse estimate from two observed minima, one can seek
a list of pairs. A hit on the very last transition is allowed. In the reverse
direction request one more transition, then recover both following rows. -/
lemma pair_iff (inverse :
    ∀ h : ℕ, 0 < h → ∃ T : ℕ, ∀ N ≥ T, ∀ x y : ℕ,
    ∃ S : Finset (ℕ × ℕ), S.card^h ≤ N ∧
    ∀ q a r b s c : ℕ,
      q.Prime → a.Prime → r.Prime → b.Prime → s.Prime → c.Prime →
      N < q → N < a → N < r → N < b → N < s → N < c →
      a*q^2 ≤ N^5 → b*r^2 ≤ N^5 → c*s^2 ≤ N^5 →
      r%3=2 → s%3=2 →
      b*r^2+1=(a+1)*(q^2+q+1) → c*s^2+1=(b+1)*(r^2+r+1) →
      min q a=x → min r b=y → (q,a) ∈ S) :
    H1 ↔
  ∃ L d T : ℕ, 0 < L ∧
    ∀ N ≥ T, ∃ U : Finset (ℕ × ℕ), U.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∃ i < L, (min (q i) (a i),min (q (i+1)) (a (i+1))) ∈ U := by
  constructor
  · rintro ⟨L,d,T,l,_,m⟩
    refine ⟨L,d,T,by omega,?_⟩
    intro N n
    obtain ⟨U,b,h⟩ := m N n
    refine ⟨U.image (fun z => (z.1,z.2.1)),(Nat.pow_le_pow_left card_image_le _).trans b,?_⟩
    intro a q box step
    obtain ⟨i,r,t⟩ := h a q box step
    exact ⟨i,by omega,mem_image.mpr ⟨_,t,rfl⟩⟩
  rintro ⟨L,d,T,l,m⟩
  obtain ⟨V,u⟩ := inverse (2*(d+1)) (by omega)
  refine ⟨L+1,2*d+1,max T V,by omega,by omega,?_⟩
  intro N n
  obtain ⟨U,b,h⟩ := m N (by omega)
  choose f s g using fun z : ℕ × ℕ => u N (by omega) z.1 z.2
  let takeRow (z y : ℕ × ℕ) := y.1.Prime ∧ y.2*y.1^2+1=(z.2+1)*(z.1^2+z.1+1)
  let nxt (z : ℕ × ℕ) := if h : ∃ y, takeRow z y then h.choose else (0,0)
  have eq (q a r w : ℕ) (pr : r.Prime) (pw : w.Prime)
      (e : w*r^2+1=(a+1)*(q^2+q+1)) : nxt (q,a)=(r,w) := by
    unfold nxt
    split
    · rename_i t
      obtain ⟨l,m⟩ := unique_pair pr pw t.choose_spec.1
        (Nat.add_right_cancel (t.choose_spec.2.trans e.symm))
      exact Prod.ext l m
    · rename_i t
      exact (t ⟨(r,w),pr,e⟩).elim
  let obs (z : ℕ × ℕ) := min z.1 z.2
  let tri (z : ℕ × ℕ) := (obs z,obs (nxt z),obs (nxt (nxt z)))
  refine ⟨(U.biUnion f).image tri,(Nat.pow_le_pow_left card_image_le _).trans
    (union_bound f b s),?_⟩
  intro a q box step
  obtain ⟨i,r,t⟩ := h a q (fun i hi => box i (by omega)) (fun i hi => step i (by omega))
  obtain ⟨pa,pq,_,_,_,na,nq,w⟩ := box i (by omega)
  obtain ⟨pb,pr,_,_,tr,nb,nr,w'⟩ := box (i+1) (by omega)
  obtain ⟨pc,ps,_,_,ts,nc,ns,w''⟩ := box (i+2) (by omega)
  have e := step i (by omega)
  have e' := step (i+1) (by omega)
  refine ⟨i,by omega,mem_image.mpr ⟨(q i,a i),mem_biUnion.mpr ⟨_,t,?_⟩,?_⟩⟩
  · exact g _ _ _ _ _ _ _ pq pa pr pb ps pc nq na nr nb ns nc w w' w'' tr ts e e' rfl rfl
  unfold tri
  rw [eq _ _ _ _ pr pb e,eq _ _ _ _ ps pc e']

theorem equivalent : H1 ↔
  ∃ L d T : ℕ, 0 < L ∧
    ∀ N ≥ T, ∃ U : Finset (ℕ × ℕ), U.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      ∃ i < L, (min (q i) (a i),min (q (i+1)) (a (i+1))) ∈ U :=
  pair_iff SigmaProgression.list_bound

#print axioms equivalent
end SigmaPairTarget
