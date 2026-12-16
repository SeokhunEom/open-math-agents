import SigmaCubicFamilyAll
import SigmaVojtaOrbit

/-! A slow block of eight steps yields a chain of six transitions. The prime-pair extraction is from the quintic reduction. -/

namespace SigmaSupercubic
noncomputable section
open Finset ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {C N M b j K : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.lean
-- Credit: @SeokhunEom
lemma step_formula {a r : ℕ} (pa : a.Prime) (pr : r.Prime) (cp : a.Coprime r) :
    σ 1 (a*r^2) = (a+1)*(r^2+r+1) := by
  have aa : σ 1 a = a+1 := by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (a^1) = ∑ k ∈ range (1+1), a^k from sigma_one_apply_prime_pow pa)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right 2),aa,
    sigma_one_apply_prime_pow pr]
  simp [sum_range_succ]
  ring

lemma prime_root {n N a r : ℕ} (cap : n ≤ N^5) (na : N< a) (rg : 1< r)
    (large : ∀ q : ℕ, 1< q → q ∣ n → N< q) (e : n=a*r^2) : r.Prime := by
  by_contra bad
  obtain ⟨q,⟨s,h⟩,qg,qs⟩ := Nat.exists_dvd_of_not_prime2 rg bad
  have sg : 1< s := by
    by_contra! small
    have := Nat.mul_le_mul_left q small
    omega
  have rd : r∣n := by rw [e]; exact dvd_mul_of_dvd_right (dvd_pow_self r (by decide)) _
  have nq := large q qg ((show q ∣ r from ⟨s,h⟩).trans rd)
  have ns := large s sg ((show s ∣ r from ⟨q,h.trans (mul_comm _ _)⟩).trans rd)
  have rp : N^2 < r := by rw [sq,h]; exact Nat.mul_lt_mul_of_lt_of_lt nq ns
  have l := Nat.mul_lt_mul_of_lt_of_lt na (Nat.pow_lt_pow_left rp (by decide : 2≠0))
  rw [e] at cap
  rw [← pow_mul,←pow_succ'] at l
  exact (Nat.not_lt_of_le cap) l

lemma prime_pair {n N : ℕ} (np : 3 ≤ N) (ng : 1< n) (cap : n ≤ N^5)
    (curr : ∀ a b : ℕ, n = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ))
    (nxt : ∀ a b : ℕ, σ 1 n-1 = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ))
    (ns : ¬ Squarefree n) (large : ∀ q : ℕ, 1< q → q∣n → N< q)
    (odd : ¬ 2 ∣ σ 1 n-1) :
    ∃ a r : ℕ, a.Prime ∧ r.Prime ∧ a≠r ∧ a%12=1 ∧ r%3=2 ∧
      N< a ∧ N< r ∧ n=a*r^2 := by
  have nz : n≠0 := by omega
  have nonsq : ¬ IsSquare n := by
    rintro ⟨t,ht⟩
    rw [←sq] at ht
    have tp : 0< t := Nat.pos_of_ne_zero (by intro z; simp [z] at ht; omega)
    rw [ht] at odd
    exact odd (even_iff_two_dvd.mp (even_step_square tp))
  obtain ⟨a,e,r,pa,ar,er,cp,eq,_,oe⟩ := normal_form nz curr nxt nonsq
  have ep := oe.pos
  have na := large a pa.one_lt (by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self a ep.ne') _)
  have ee : e=1 := by
    by_contra ne
    have d : 5≤ e := by omega
    have w : N^5< a^e := (Nat.pow_lt_pow_left na (by decide : 5≠0)).trans_le
      (Nat.pow_le_pow_right pa.pos d)
    have rp : 0< r := Nat.pos_of_ne_zero (by intro z; simp [z] at eq; omega)
    have := w.trans_le (Nat.le_mul_of_pos_right _ (pow_pos rp 2))
    omega
  rw [ee,pow_one] at eq
  have rg : 1< r := by
    by_contra! bad
    interval_cases r
    · simp at eq; omega
    · simp at eq; exact ns (eq.symm ▸ pa.squarefree)
  have pr := prime_root cap na rg large eq
  have nr := large r rg (by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
  have ne : a≠r := fun h => pa.coprime_iff_not_dvd.mp cp (h ▸ dvd_refl _)
  refine ⟨a,r,pa,pr,ne,ar,?_,na,nr,eq⟩
  have nt : ¬3∣r := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h
    omega
  by_contra b
  have m : r%3=1 := by omega
  apply no_three nz nxt
  rw [eq,step_formula pa pr cp]
  apply dvd_mul_of_dvd_right
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (r^2) r,Nat.pow_mod,m]


lemma gain_of_dvd {x y q : ℕ} (xp : 1 < x) (xy : x< y) (st : y+1=σ 1 x)
    (ql : 1 < q) (dvd : q∣x) : x ≤ q*(y-x) := by
  obtain ⟨d,eq⟩ := dvd
  have dp : 0< d := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at eq; omega)
  have lt : d< x := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right ql dp
  suffices d≤ y-x from eq.le.trans (Nat.mul_le_mul_left _ this)
  by_cases one : d=1
  · omega
  have sub : ({1,d,x} : Finset ℕ) ⊆ x.divisors := by
    have dvd : d∣x := by rw [eq]; exact dvd_mul_left _ _
    simp [insert_subset_iff,Nat.mem_divisors,dvd,show x≠0 by omega]
  have l := sum_le_sum_of_subset (f:=id) sub
  simp [Ne.symm one,show 1≠x by omega,lt.ne,←sigma_one_apply] at l
  omega

lemma short_chain {x : ℕ → ℕ} {N L b : ℕ} (np : 3≤ N)
    (mono : StrictMono x) (pos : ∀ i, 1 < x i) (st : ∀ i, x (i+1)+1 = σ 1 (x i))
    (ok : ∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ))
    (ns : ∀ i, ¬ Squarefree (x i))
    (cap : x (b+(L+2))≤ N^5) (slow : N*(x (b+(L+2))-x b)< x b) :
    ∃ a r : ℕ → ℕ,
      (∀ i ≤ L, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) ∧
      (∀ i < L, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) ∧
      (∀ i ≤ L, x (b+i) = a i * r i^2) := by
  have step (i : ℕ) : σ 1 (x i)-1 = x (i+1) := by rw [←st,Nat.add_sub_cancel]
  have large (i : ℕ) (hi : i≤ L+1) (q : ℕ) (hq : 1< q) (dvd : q∣x (b+i)) :
      N< q := by
    by_contra! small
    have u := mono.monotone (show b ≤ b+i by omega)
    have v := mono.monotone (show (b+i).succ ≤ b+(L+2) by omega)
    have g := gain_of_dvd (pos _) (mono (Nat.lt_succ_self _)) (st _) hq dvd
    exact slow.not_ge (u.trans (g.trans (Nat.mul_le_mul small (by omega))))
  have pairs (i : ℕ) : ∃ a r : ℕ, i≤ L →
      a.Prime ∧ r.Prime ∧ a≠r ∧ a%12=1 ∧ r%3=2 ∧
        N< a ∧ N< r ∧ x (b+i) = a*r^2 := by
    by_cases h : i≤ L
    · have e := prime_pair np (pos (b+i))
        ((mono.monotone (by omega : b+i ≤ b+(L+2))).trans cap) (ok _)
        (by rw [step]; exact ok _) (ns _) (large _ (by omega))
        (by rw [step,add_assoc]; intro d; have := large (i+1) (by omega) 2 (by decide) d; omega)
      obtain ⟨a,r,t⟩ := e
      exact ⟨a,r,fun _ => t⟩
    exact ⟨0,0,fun e => (h e).elim⟩
  choose a r row using pairs
  refine ⟨a,r,?_,?_,fun i hi => (row i hi).2.2.2.2.2.2.2⟩
  · intro i hi
    obtain ⟨pa,pr,ne,res,rr,na,nr,e⟩ := row i hi
    exact ⟨pa,pr,ne,res,rr,na,nr,e ▸ (mono.monotone (by omega : b+i≤ b+(L+2))).trans cap⟩
  intro i hi
  obtain ⟨pa,pr,ne,_,_,_,_,e⟩ := row i hi.le
  have cp := pa.coprime_iff_not_dvd.mpr fun h => ne ((Nat.prime_dvd_prime_iff_eq pa pr).mp h)
  have f := (row (i+1) hi).2.2.2.2.2.2.2
  rw [←f,←add_assoc,st,e,step_formula pa pr cp]


theorem eight (s : Chain x) (ns : ∀ i, ¬ Squarefree (x i)) (np : 3 ≤ N)
    (cap : x (b+8) ≤ N^5) (slow : N*(x (b+8)-x b)< x b) :
    ∃ a q, SigmaSieve.Chain N 6 a q ∧ ∀ j ≤ 6, x (b+j) = a j*q j^2 := by
  obtain ⟨a,q,p,e,d⟩ := short_chain (L:=6) (b:=b) np s.inc s.gt s.edge s.allowed ns cap slow
  exact ⟨a,q,⟨p,e⟩,d⟩

#print axioms prime_pair
#print axioms short_chain
#print axioms eight
end
end SigmaSupercubic

/-! On any dyadic interval below a fixed cubic cap, fewer than N of the 256 N disjoint eight-step blocks can be slow. -/

namespace SigmaSupercubic
noncomputable section
open Finset ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {C N M b j K : ℕ}

theorem doubling (s : Chain x) (ns : ∀ i, ¬ Squarefree (x i))
    (p : 3 ≤ N) (q : C ≤ N) (h : SigmaCubicFamily.Bound C 1 N)
    (cap : x (4096*N) ≤ C*N^3) : 256*x (2048*N) ≤ x (4096*N) := by
  let t (i : ℕ) := 2048*N+8*i
  let y (i : ℕ) := x (t i)
  have ym : Monotone y := fun _ _ g => s.inc.monotone (by unfold t; omega)
  let P (i : ℕ) := N*(y (i+1)-y i)< x (2048*N)
  let S := (range (256*N)).filter P
  have ir (i : ℕ) (hi : i∈S) : t i + 8 ≤ 4096*N := by
    have := mem_range.mp (mem_filter.mp hi).1
    unfold t
    omega
  have lim : C*N^3 ≤ N^5 := by
    have a := Nat.mul_le_mul_right (N^3) q
    rw [←pow_succ'] at a
    exact a.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have sc : S.card < N := by
    have r : 1*S.card < N := by
      apply SigmaCubicFamily.segment h (by omega) s.inc (t:=t)
      · intro i j e
        unfold t at e
        omega
      · exact fun i hi => (s.inc.monotone (by have := ir i hi; omega)).trans cap
      intro i hi
      apply eight s ns p (((s.inc.monotone (ir i hi)).trans cap).trans lim)
      have a := (mem_filter.mp hi).2
      change N*(x (2048*N+8*(i+1))-x (t i))< x (2048*N) at a
      rw [Nat.mul_succ,←Nat.add_assoc] at a
      exact a.trans_le (s.inc.monotone (Nat.le_add_right _ _))
    simpa using r
  let U := (range (256*N)).filter (fun j => ¬ P j)
  have c : S.card+U.card=256*N :=
    (card_filter_add_card_filter_not (s:=range (256*N)) P).trans (card_range _)
  have lower : ∑ _i ∈ U, x (2048*N) ≤ ∑ i ∈ U, N*(y (i+1)-y i) :=
    sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at lower
  have a := (Nat.mul_le_mul_right _ (show N*255 ≤ U.card by omega)).trans
    (lower.trans (sum_le_sum_of_subset (filter_subset _ (range (256*N)))))
  rw [←Finset.mul_sum,sum_range_tsub ym,Nat.mul_assoc] at a
  have l := Nat.le_of_mul_le_mul_left a (by omega : 0< N)
  change 255*x (2048*N) ≤ x (2048*N+8*(256*N))-x (2048*N+8*0) at l
  rw [show 2048*N+8*(256*N)=4096*N by omega,Nat.mul_zero,Nat.add_zero] at l
  have := s.inc.monotone (show 2048*N ≤ 4096*N by omega)
  omega

#print axioms doubling
end
end SigmaSupercubic

/-! An induction below the cubic cap amplifies the local growth estimate into a uniform supercubic lower bound. -/

namespace SigmaSupercubic
noncomputable section
open Finset ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {C N M b j K : ℕ}

def Amplifies (C M : ℕ) (x : ℕ → ℕ) :=
  ∀ j ≥ M, x j ≤ C*j^3 → ∃ b < j, j ≤ 4*b ∧ 256*x b ≤ x j

theorem uniform (p : 0< C) : ∃ M, ∀ {x : ℕ → ℕ}, Chain x →
    (∀ i, ¬ Squarefree (x i)) → Amplifies C M x := by
  let D := C*8192^3
  obtain ⟨B,g⟩ := SigmaCubicFamily.count (show 0< D by unfold D; positivity) 1
  refine ⟨4096*(B+D+3),?_⟩
  intro x s ns j hj low
  let N := j/4096
  have big : B+D+3 ≤ N := by unfold N; omega
  have lt : 2048*N < j := by unfold N; omega
  have le : j ≤ 8192*N := by unfold N; omega
  have cap : x (4096*N) ≤ D*N^3 := calc
    _ ≤ x j := s.inc.monotone (Nat.mul_div_le _ _)
    _ ≤ C*j^3 := low
    _ ≤ C*(8192*N)^3 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left le 3)
    _ = D*N^3 := by unfold D; rw [Nat.mul_pow, Nat.mul_assoc]
  refine ⟨2048*N,lt,by omega,?_⟩
  exact (doubling s ns (by omega) (by omega) (g N (by omega)) cap).trans
    (s.inc.monotone (Nat.mul_div_le _ _))

theorem descend (p : ∀ j, 1 < x j) (h : Amplifies C M x) :
    ∀ j, x j ≤ C*j^3 → j^4 ≤ M^4*x j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro low
    by_cases small : j < M
    · exact (Nat.pow_le_pow_left small.le 4).trans (Nat.le_mul_of_pos_right _ (by have := p j; omega))
    obtain ⟨b,lt,le,g⟩ := h j (by omega) low
    have w : x b ≤ C*b^3 := by
      have l : 256*x b ≤ C*(4*b)^3 :=
        (g.trans low).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3))
      rw [show C*(4*b)^3=64*(C*b^3) by ring] at l
      omega
    calc
      _ ≤ (4*b)^4 := Nat.pow_le_pow_left le 4
      _ = 256*b^4 := by ring
      _ ≤ 256*(M^4*x b) := Nat.mul_le_mul_left _ (ih b lt w)
      _ = M^4*(256*x b) := by ring
      _ ≤ M^4*x j := Nat.mul_le_mul_left _ g

theorem growth (p : 0< C) : ∃ J, ∀ {x : ℕ → ℕ}, Chain x →
    (∀ i, ¬ Squarefree (x i)) → ∀ j≥ J, C*j^3 < x j := by
  obtain ⟨M,g⟩ := uniform p
  refine ⟨M^4*C+1,?_⟩
  intro x s ns j hj
  by_contra! low
  have a := (descend s.gt (g s ns) j low).trans (Nat.mul_le_mul_left (M^4) low)
  rw [pow_succ',←Nat.mul_assoc] at a
  exact (show M^4*C < j from hj).not_ge
    (Nat.le_of_mul_le_mul_right a (pow_pos (by omega) 3))

#print axioms uniform
#print axioms descend
#print axioms growth
end
end SigmaSupercubic

/-! An orbit satisfying the unitary residue condition with no squarefree term eventually exceeds every fixed multiple of the cube of its index. The threshold is uniform in the starting value. -/

namespace SigmaSupercubic
noncomputable section
open Finset ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {C N M b j K : ℕ}

theorem orbit (p : 0< C) :
    ∃ J : ℕ, ∀ n : ℕ, 1 < n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j ≥ J, C*j^3 < (fun m : ℕ => σ 1 m - 1)^[j] n := by
  obtain ⟨J,t⟩ := growth p
  refine ⟨J,?_⟩
  intro n hn allowed
  apply or_iff_not_imp_left.mpr
  intro miss
  push Not at miss
  let x (i : ℕ) := (fun m : ℕ => σ 1 m - 1)^[i] n
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' _ _ _
  have ns (i : ℕ) : ¬Squarefree (x i) := miss i
  have comp (i : ℕ) : ¬(x i).Prime := fun p => ns i p.squarefree
  have pos (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (strict_step ih (comp i))
  have mono : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact strict_step (pos i) (comp i)
  have st (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (by have := pos i; omega : x i≠0))]
  exact t (x:=x) ⟨pos,st,allowed,comp,mono⟩ ns

theorem slow_subsequence (p : 0< C) (n : ℕ) (hn : 1 < n)
    (allowed : ∀ i, Allowed ((fun m : ℕ => σ 1 m - 1)^[i] n))
    (low : ∀ J : ℕ, ∃ j ≥ J, (fun m : ℕ => σ 1 m - 1)^[j] n ≤ C*j^3) :
    ∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n) := by
  obtain ⟨J,g⟩ := orbit p
  obtain ⟨j,e,l⟩ := low J
  exact (g n hn allowed).resolve_right fun h => l.not_gt (h j e)

#print axioms orbit
#print axioms slow_subsequence
end
end SigmaSupercubic
