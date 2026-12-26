import SigmaHeavyBalanced

/-! At the ninth-power cutoff the square part has at most three prime
factors, counted with multiplicity. Only a sixth power can escape the
residue restriction on those primes. -/

namespace SigmaOutcrop
noncomputable section
open Finset ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaHeavy (Rough Simple Balanced split_root third_forbidden sigma_two)
variable {a q r s u v i M n : ℕ} {x : ℕ → ℕ}

structure SevenAt (M n a q r s : ℕ) : Prop where
  pa : a.Prime
  pq : q.Prime
  pr : r.Prime
  ps : s.Prime
  aq : a≠q
  ar : a≠r
  as₀ : a≠s
  ha : a%12=1
  la : M< a
  lq : M< q
  lr : M< r
  ls : M< s
  eq : n=a*(q*r*s)^2
  wa : a*M^6< n
  wq : q*M^6< n
  wr : r*M^6< n
  ws : s*M^6< n
  residues : (q=r ∧ r=s) ∨ (q%3=2 ∧ r%3=2 ∧ s%3=2)

def Seven (M n : ℕ) := ∃ a q r s : ℕ,SevenAt M n a q r s

lemma SevenAt.distinct (z : SevenAt M n a q r s) (h : q≠r ∨ r≠s) :
    q%3=2 ∧ r%3=2 ∧ s%3=2 :=
  z.residues.resolve_left fun t => h.elim (fun b => b t.1) (fun b => b t.2)

lemma cube (b : M< q) (c : M< r) (d : M< s) : M^3< q*r*s := by
  rw [pow_succ,sq]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt b c) d

lemma first_prime (m : 1≤ M) (h : Rough M n) (k : n≤ M^9)
    (p : M< a) (b : M< q) (c : M< r) (d : M< s) (z : n=a*(q*r*s)^2) :
    q.Prime := by
  have f : q∣n := by
    rw [z]
    exact dvd_mul_of_dvd_right (((dvd_mul_right q r).trans
      (dvd_mul_right (q*r) s)).trans (dvd_pow_self _ (by decide))) _
  by_contra e
  obtain ⟨u,v,y,w,g⟩ := split_root h f (m.trans_lt b) e
  have t : M^4< q*r*s := by
    rw [pow_succ,g]
    exact Nat.mul_lt_mul_of_lt_of_lt (cube y w c) d
  have l : M*(M^4)^2 < a*(q*r*s)^2 :=
    Nat.mul_lt_mul_of_lt_of_lt p (Nat.pow_lt_pow_left t (by decide))
  rw [←pow_mul,←pow_succ',←z] at l
  exact l.not_ge k

lemma width (p : M< a) (b : M< q) (c : M< r) (d : M< s) (z : n=a*(q*r*s)^2) :
    a*M^6< n ∧ q*M^6< n ∧ r*M^6< n ∧ s*M^6< n := by
  have w := cube b c d
  have t {j k : ℕ} (j₀ : M< j) (k₀ : M^3< k) :
      j*M^6< j*(k*(q*r*s)) := by
    rw [show M^6=M^3*M^3 by ring]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt k₀ w)
      (Nat.zero_lt_of_lt j₀)
  rw [z]
  exact ⟨by simpa only [sq] using t p w,
    (t b (cube p c d)).trans_eq (by ring),
    (t c (cube p b d)).trans_eq (by ring),
    (t d (cube p b c)).trans_eq (by ring)⟩

lemma rem_one (p : q.Prime) (h : 3< q) (n : q%3≠2) : q%3=1 := by
  have f : ¬3∣q := by
    intro g
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).mp g
    omega
  omega

lemma once (z : Chain x) (p : q.Prime) (h : 3< q)
    (c : q.Coprime v) (e : x i=q^2*v) : q%3=2 := by
  by_contra b
  apply third_forbidden z i
  rw [e,isMultiplicative_sigma.map_mul_of_coprime (c.pow_left 2)]
  exact dvd_mul_of_dvd_left (sigma_two p (rem_one p h b)) _

lemma sigma_prime (p : a.Prime) : σ 1 a=a+1 := by
  simpa [sum_range_succ,add_comm] using
    (show σ 1 (a^1) = ∑ j ∈ range (1+1), a^j from sigma_one_apply_prime_pow p)

lemma sigma_four (p : q.Prime) (h : q%3=1) : σ 1 (q^4)%3=2 := by
  have c : (q:ZMod 3)=1 := by rw [←ZMod.natCast_mod q 3,h,Nat.cast_one]
  have y : (↑(σ 1 (q^4)):ZMod 3)=2 := by
    rw [sigma_one_apply_prime_pow p]
    simp only [sum_range_succ,sum_range_zero,Nat.cast_add,Nat.cast_pow,c,Nat.cast_zero,one_pow]
    decide
  simpa only [ZMod.val_natCast,show (2:ZMod 3).val=2 by decide] using congrArg ZMod.val y

lemma sigma_square (p : q.Prime) (h : q%3=2) : σ 1 (q^2)%3=1 := by
  have c : (q:ZMod 3)=2 := by rw [←ZMod.natCast_mod q 3,h];norm_num
  have y : (↑(σ 1 (q^2)):ZMod 3)=1 := by
    rw [sigma_one_apply_prime_pow p]
    simp only [sum_range_succ,sum_range_zero,Nat.cast_add,Nat.cast_pow,c,Nat.cast_zero]
    decide
  simpa only [ZMod.val_natCast,show (1:ZMod 3).val=1 by decide] using congrArg ZMod.val y

lemma sixth (p : q.Prime) : σ 1 (q^6)%3=1 := by
  have h : ∀ t : ZMod 3, (∑ j ∈ range 7,t^j)=1 := by decide
  have y : (↑(σ 1 (q^6)):ZMod 3)=1 := by
    rw [sigma_one_apply_prime_pow p,Nat.cast_sum]
    simpa only [Nat.cast_pow] using h q
  simpa only [ZMod.val_natCast,show (1:ZMod 3).val=1 by decide] using congrArg ZMod.val y

lemma triple_residue (pa : a.Prime) (p : q.Prime) (c : a.Coprime q)
    (ha : a%12=1) : σ 1 (a*q^6)%3=2 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (c.pow_right 6),
    sigma_prime pa,Nat.mul_mod,sixth p,show (a+1)%3=2 by omega]

lemma twice (z : Chain x) (p : a.Prime) (b : q.Prime) (c : r.Prime)
    (u : a.Coprime q) (v : a.Coprime r) (w : q≠r) (ha : a%12=1)
    (lq : 3< q) (lr : 3< r) (t : ¬3∣x (i+1)) (e : x i=a*(q*q*r)^2) :
    q%3=2 := by
  have j := (Nat.coprime_primes b c).mpr w
  have f : r%3=2 := once z c lr (v.symm.mul_right (j.symm.pow_right 4))
    (e.trans (by ring))
  by_contra bad
  have g := sigma_four b (rem_one b lq bad)
  have y : σ 1 (x i)%3=1 := by
    rw [e,show a*(q*q*r)^2=a*(q^4*r^2) by ring,
      isMultiplicative_sigma.map_mul_of_coprime ((u.pow_right 4).mul_right (v.pow_right 2)),
      isMultiplicative_sigma.map_mul_of_coprime ((j.pow_left 4).pow_right 2),
      sigma_prime p,Nat.mul_mod,Nat.mul_mod (σ 1 (q^4)),g,sigma_square c f,
      show (a+1)%3=2 by omega]
  rw [←z.edge] at y
  omega

lemma residue (z : Chain x) (p : a.Prime) (b : q.Prime) (c : r.Prime) (d : s.Prime)
    (u : a.Coprime q) (v : a.Coprime r) (w : a.Coprime s) (ha : a%12=1)
    (lq : 3< q) (lr : 3< r) (ls : 3< s) (t : ¬3∣x (i+1)) (e : x i=a*(q*r*s)^2)
    (k : ¬(q=r ∧ r=s)) : q%3=2 := by
  by_cases h : q=r
  · subst r
    exact twice z p b d u w (fun g => k ⟨rfl,g⟩) ha lq ls t e
  by_cases j : q=s
  · subst s
    exact twice z p b c u v h ha lq lr t (e.trans (by ring))
  have g := (Nat.coprime_primes b c).mpr h
  have f := (Nat.coprime_primes b d).mpr j
  exact once z b lq (u.symm.mul_right ((g.mul_right f).pow_right 2)) (e.trans (by ring))

lemma seven (z : Chain x) (m : 3≤ M) (h : Rough M (x i)) (t : Rough M (x (i+1)))
    (k : x i≤ M^9) (p : a.Prime) (ha : a%12=1) (la : M< a)
    (b : M< q) (c : M< r) (d : M< s) (g : a.Coprime (q*r*s)) (e : x i=a*(q*r*s)^2) :
    SevenAt M (x i) a q r s := by
  have nt : ¬3∣x (i+1) := fun w => m.not_gt (t 3 (by decide) w)
  have m₁ : 1≤ M := by omega
  have pq := first_prime m₁ h k la b c d e
  have pr := first_prime m₁ h k la c b d (e.trans (by ring))
  have ps := first_prime m₁ h k la d b c (e.trans (by ring))
  have u := Nat.Coprime.of_dvd_right ((dvd_mul_right q r).trans (dvd_mul_right (q*r) s)) g
  have v := Nat.Coprime.of_dvd_right ((dvd_mul_left r q).trans (dvd_mul_right (q*r) s)) g
  have w := Nat.Coprime.of_dvd_right (dvd_mul_left s (q*r)) g
  obtain ⟨wa,wq,wr,ws⟩ := width la b c d e
  refine ⟨p,pq,pr,ps,(Nat.coprime_primes p pq).mp u,(Nat.coprime_primes p pr).mp v,
    (Nat.coprime_primes p ps).mp w,ha,la,b,c,d,e,wa,wq,wr,ws,?_⟩
  by_cases y : q=r ∧ r=s
  · exact .inl y
  have lq := m.trans_lt b
  have lr := m.trans_lt c
  have ls := m.trans_lt d
  exact .inr ⟨residue z p pq pr ps u v w ha lq lr ls nt e y,
    residue z p pr pq ps v u w ha lr lq ls nt (e.trans (by ring))
      (fun j => y ⟨j.1.symm,j.1.trans j.2⟩),
    residue z p ps pq pr w u v ha ls lq lr nt (e.trans (by ring))
      (fun j => y ⟨j.2,(j.1.trans j.2).symm⟩)⟩

lemma composite (z : Chain x) (m : 3≤ M) (h : Rough M (x i)) (t : Rough M (x (i+1)))
    (k : x i≤ M^9) (p : a.Prime) (ha : a%12=1) (la : M< a)
    (b : M< u) (c : M< v) (g : a.Coprime (u*v)) (e : x i=a*(u*v)^2)
    (f : ¬u.Prime) : Seven M (x i) := by
  have du : u∣x i := by
    rw [e]
    exact dvd_mul_of_dvd_right ((dvd_mul_right u v).trans (dvd_pow_self _ (by decide))) _
  obtain ⟨q,r,lq,lr,rfl⟩ := split_root h du (by omega) f
  exact ⟨a,q,r,v,seven z m h t k p ha la lq lr c g e⟩

lemma form (z : Chain x) (m : 3≤ M) (h : Rough M (x i)) (t : Rough M (x (i+1)))
    (c : x i≤ M^9) :
    ∃ a u : ℕ,a.Prime ∧ a%12=1 ∧ M< a ∧ 1< u ∧ a.Coprime u ∧ x i=a*u^2 := by
  have nz : x i≠0 := (Nat.zero_lt_of_lt (z.gt i)).ne'
  rcases z.form i with ⟨u,e⟩|⟨a,j,u,p,ha,r,g,e⟩
  · rw [←sq] at e
    have y : 0< u := Nat.pos_of_ne_zero (by intro v; simp [v] at e;contradiction)
    have b := even_iff_two_dvd.mp (even_step_square y)
    rw [←e,←z.edge,Nat.add_sub_cancel] at b
    have := t 2 (by decide) b
    omega
  have y : 0< u := Nat.pos_of_ne_zero (by intro v; simp [v] at e;contradiction)
  have la : M< a := h _ p.one_lt (by
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have j₀ : j=1 := by
    by_contra f
    have w : M^9< a^j := (Nat.pow_lt_pow_left la (by decide : 9≠0)).trans_le
      (Nat.pow_le_pow_right p.pos (by omega))
    exact c.not_gt (w.trans_le (e.symm ▸ Nat.le_mul_of_pos_right _ (pow_pos y 2)))
  rw [j₀,pow_one] at e
  have b : 1< u := by
    by_contra! f
    apply z.np i
    simpa [e,show u=1 by omega] using p
  exact ⟨a,u,p,ha,la,b,g,e⟩

lemma balanced {B : ℕ} (z : Chain x) (m : 3≤ M) (t : Rough M (x (i+1)))
    (y : x i≤ B*M^4) (p : a.Prime) (ha : a%12=1) (la : M< a)
    (b : M< q) (c : M< r) (pq : q.Prime) (pr : r.Prime) (e : x i=a*(q*r)^2) :
    Balanced M B (x i) := by
  have nt : ¬3∣x (i+1) := fun w => m.not_gt (t 3 (by decide) w)
  have f : x i=a*(r*q)^2 := by rw [mul_comm r q,e]
  have u : a≠q := by rintro rfl;exact SigmaHeavy.diagonal z p pr ha e
  have v : a≠r := by rintro rfl;exact SigmaHeavy.diagonal z p pq ha f
  have d := SigmaHeavy.residue z (m.trans_lt b) p pq pr ha e (.inr nt)
  have w := SigmaHeavy.residue z (m.trans_lt c) p pr pq ha f (.inr nt)
  obtain ⟨wa,wq,wr⟩ := SigmaHeavy.width (by omega : 0< M) la b c e
  exact ⟨a,q,r,p,pq,pr,u,v,ha,d,w,la,lt_of_mul_lt_mul_right (wa.trans_le y) (Nat.zero_le _),
    b,lt_of_mul_lt_mul_right (wq.trans_le y) (Nat.zero_le _),
    c,lt_of_mul_lt_mul_right (wr.trans_le y) (Nat.zero_le _),e⟩

theorem classify_of {B : ℕ} (s : Chain x) (m : 3≤ M) (h : Rough M (x i))
    (t : Rough M (x (i+1))) (c : x i≤ M^9) (y : x i≤ B*M^4) :
    Simple (x i) ∨ Balanced M B (x i) ∨ Seven M (x i) := by
  obtain ⟨a,u,p,ha,la,b,g,e⟩ := form s m h t c
  have f : u∣x i := by rw [e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  by_cases k : u.Prime
  · exact .inl ⟨a,u,p,k,(Nat.coprime_primes p k).mp g,
      once s k (m.trans_lt (h _ b f)) g.symm (e.trans (mul_comm _ _)),e⟩
  obtain ⟨q,r,lq,lr,rfl⟩ := split_root h f b k
  right
  by_cases pq : q.Prime
  · by_cases pr : r.Prime
    · exact .inl (balanced s m t y p ha la lq lr pq pr e)
    rw [mul_comm q r] at g e
    exact .inr (composite s m h t c p ha la lr lq g e pr)
  exact .inr (composite s m h t c p ha la lq lr g e pq)

theorem classify (s : Chain x) (m : 3≤ M) (h : Rough M (x i))
    (t : Rough M (x (i+1))) (c : x i≤ M^9) :
    Simple (x i) ∨ Balanced M (M^9) (x i) ∨ Seven M (x i) :=
  classify_of s m h t c (c.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)))

#print axioms SevenAt.mk
#print axioms Seven
#print axioms SevenAt.distinct
#print axioms cube
#print axioms first_prime
#print axioms width
#print axioms rem_one
#print axioms once
#print axioms sigma_prime
#print axioms sigma_four
#print axioms sigma_square
#print axioms sixth
#print axioms triple_residue
#print axioms twice
#print axioms residue
#print axioms seven
#print axioms composite
#print axioms form
#print axioms balanced
#print axioms classify_of
#print axioms classify

end
end SigmaOutcrop

