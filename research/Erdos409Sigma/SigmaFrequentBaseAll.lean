import SigmaVojtaOrbit

/-! Bounded cofactors and long simple intervals in the sigma iteration. -/

-- Source: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta

/-! Eventual periodicity of powers modulo an arbitrary positive modulus. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p a b e f m n k d B L R Q u v N : ℕ}

theorem repeat_finite {A : Type} [Finite A] (g : ℕ → A) : ∃ a b, a< b ∧ g a=g b := by
  obtain ⟨a,b,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite g
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact ⟨a,b,lt,h⟩
  exact ⟨b,a,lt,h.symm⟩

theorem power_period (p : ℕ) (hm : 0< m) : ∃ N d : ℕ, 0< d ∧
    ∀ a b : ℕ, N≤ a → N≤ b → a ≡ b [MOD d] → p^a ≡ p^b [MOD m] := by
  let g (n : ℕ) : Fin m := ⟨p^n%m,Nat.mod_lt _ hm⟩
  obtain ⟨i,j,lt,h⟩ := repeat_finite g
  have v : p^i ≡ p^j [MOD m] := congrArg Fin.val h
  let d := j-i
  have step (a : ℕ) (ha : i≤ a) : p^a ≡ p^(a+d) [MOD m] := by
    have t := v.mul_right (p^(a-i))
    rw [← pow_add,← pow_add,Nat.add_sub_of_le ha,show j+(a-i)=a+d by unfold d; omega] at t
    exact t
  have run (a k : ℕ) (ha : i≤ a) : p^a ≡ p^(a+d*k) [MOD m] := by
    induction k with
    | zero => rw [mul_zero,add_zero]
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact ih.trans (step _ (by omega))
  have aux (a b : ℕ) (ha : i≤ a) (ab : a≤ b) (q : a ≡ b [MOD d]) :
      p^a ≡ p^b [MOD m] := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' ab).mp q
    rw [show b=a+d*k by omega]
    exact run _ _ ha
  refine ⟨i,d,Nat.sub_pos_of_lt lt,?_⟩
  intro a b ha hb q
  rcases le_total a b with h|h
  · exact aux a b ha h q
  exact (aux b a hb h q.symm).symm

lemma geom (hp : p.Prime) (n : ℕ) : σ 1 (p^n)*(p-1)+1=p^(n+1) := by
  rw [sigma_one_apply_prime_pow hp,geom_sum_mul_of_one_le hp.pos,
    Nat.sub_add_cancel (show 1≤ p^(n+1) from pow_pos hp.pos _)]

lemma sigma_agree (hp : p.Prime) (co : a.Coprime p)
    (t : p^e ≡ p^f [MOD (p-1)*m]) :
    σ 1 (a*p^e) ≡ σ 1 (a*p^f) [MOD m] := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (co.pow_right e),
    isMultiplicative_sigma.map_mul_of_coprime (co.pow_right f)]
  apply Nat.ModEq.mul_left
  apply Nat.ModEq.mul_left_cancel' (show p-1≠0 from (Nat.sub_pos_of_lt hp.one_lt).ne')
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
  rw [mul_comm (p-1) (σ 1 _),mul_comm (p-1) (σ 1 _),geom hp,geom hp,pow_succ,pow_succ]
  exact t.mul_right _

end
end SigmaFrequentBase

/-! A deterministic return of a coefficient and exponent residue forces arithmetic progressions of exponents. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p B d : ℕ} {u e : ℕ → ℕ}

def Determined (u e : ℕ → ℕ) (d : ℕ) :=
  ∀ i j : ℕ, u i=u j → e i ≡ e j [MOD d] →
    u (i+1)=u (j+1) ∧ e (i+1)+e j=e (j+1)+e i

lemma joined (g : Determined u e d) {i j : ℕ} (same : u i=u j) (h : e i ≡ e j [MOD d])
    (k : ℕ) : u (i+k)=u (j+k) ∧ e (i+k) ≡ e (j+k) [MOD d] ∧
      e (i+k)+e j=e (j+k)+e i := by
  induction k with
  | zero => exact ⟨same,h,add_comm ..⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := g _ _ ih.1 ih.2.1
    refine ⟨a,Nat.ModEq.add_right_cancel ih.2.1.symm ?_,?_⟩
    · exact congrArg (fun n : ℕ => n%d) b
    have w := ih.2.2
    rw [← Nat.add_assoc,← Nat.add_assoc]
    omega

theorem drift (g : Determined u e d) (bound : ∀ i, u i ≤ B) (dp : 0< d)
    (inc : StrictMono (fun i => u i*p^e i)) (pp : 0< p) :
    ∃ i l t : ℕ, 0< l ∧ 0< t ∧ ∀ k : ℕ, u (i+l*k)=u i ∧ e (i+l*k)=e i+t*k := by
  let col (i : ℕ) : Fin (B+1) × Fin d := (⟨u i,Nat.lt_succ_of_le (bound i)⟩,
    ⟨e i%d,Nat.mod_lt _ dp⟩)
  obtain ⟨i,j,hij,h⟩ := repeat_finite col
  have a : u i=u j := congrArg (fun v => v.1.val) h
  have b : e i ≡ e j [MOD d] := congrArg Fin.val (congrArg Prod.snd h)
  have lt : e i< e j := by
    by_contra! bad
    have t := inc hij
    change u i*p^e i< u j*p^e j at t
    rw [a] at t
    exact t.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp bad))
  let l := j-i
  have eq : i+l=j := Nat.add_sub_of_le hij.le
  refine ⟨i,l,e j-e i,Nat.sub_pos_of_lt hij,Nat.sub_pos_of_lt lt,?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨w,_,r⟩ := joined g a b (l*k)
    rw [Nat.mul_succ,Nat.mul_succ,add_comm (l*k),← add_assoc,eq]
    exact ⟨w.symm.trans ih.1,by omega⟩

#print axioms drift

end
end SigmaFrequentBase

/-! A simple successor contradicts a periodic drift in the distinguished exponent. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p B d : ℕ} {u e : ℕ → ℕ}

def Successors (p B : ℕ) (u e : ℕ → ℕ) :=
  ∀ i : ℕ, ∃ a r : ℕ, 0< a ∧ a≤ B ∧ r.Prime ∧ B< r ∧ p< r ∧
    i≤ a*r ∧ a*r+1=σ 1 (u i*p^e i)

theorem reject (pr : p.Prime) (g : Determined u e d) (dp : 0< d)
    (bound : ∀ i, u i≤ B) (cop : ∀ i, (u i).Coprime p)
    (inc : StrictMono (fun i => u i*p^e i)) (after : Successors p B u e) : False := by
  obtain ⟨i,l,t,lp,_,w⟩ := drift g bound dp inc pr.pos
  obtain ⟨a,r,_,_,rp,rb,hr,_,eq⟩ := after i
  let M := (p-1)*r
  have mp : 0< M := Nat.mul_pos (Nat.sub_pos_of_lt pr.one_lt) rp.pos
  have pc : p.Coprime M := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_self_sub_right pr.pos).mpr (Nat.coprime_one_right _),
      (Nat.coprime_primes pr rp).mpr hr.ne⟩
  let k := M.totient*(B*r+1)
  let j := i+l*k
  have big : B*r< j :=
    calc
      _ < B*r+1 := Nat.lt_succ_self _
      _ ≤ k := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr mp)
      _ ≤ l*k := Nat.le_mul_of_pos_left _ lp
      _ ≤ _ := Nat.le_add_left _ _
  have z : p^e j ≡ p^e i [MOD M] := by
    unfold j
    rw [(w k).2,show t*k=M.totient*(t*(B*r+1)) by unfold k; ring,pow_add,pow_mul]
    have v := ((Nat.ModEq.pow_totient pc).pow (t*(B*r+1))).mul_left (p^e i)
    rwa [one_pow,mul_one] at v
  have v := sigma_agree pr (cop i) z
  have b : u j=u i := (w k).1
  obtain ⟨c,q,cp,cb,qp,_,_,jb,jq⟩ := after j
  rw [← eq,← b,← jq] at v
  have h : c*q ≡ a*r [MOD r] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) v
  have dv := Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ..)))
  have co := rp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt cp (cb.trans_lt rb))
  have rq := (Nat.prime_dvd_prime_iff_eq rp qp).mp (co.dvd_of_dvd_mul_left dv)
  rw [← rq] at jb
  exact big.not_ge (jb.trans (Nat.mul_le_mul_right _ cb))

#print axioms reject

end
end SigmaFrequentBase

/-! Bounded ratios of powers are determined by a single sufficiently large congruence. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p a b e f m n k d B L R Q u v N : ℕ}

lemma scaled (pr : p.Prime) (small : b≤ B) (lo : p^e≤ b*p^f) (hi : b*p^f≤ u*p^e) :
    ∃ t : ℕ, t≤ p^B*u ∧ p^B*(b*p^f)=t*p^e := by
  have le : e≤ B+f := by
    have w : p^e≤ p^(B+f) := by
      rw [pow_add]
      exact lo.trans (Nat.mul_le_mul_right _
        (small.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left pr.two_le _))))
    by_contra! bad
    exact w.not_gt (Nat.pow_lt_pow_right pr.one_lt bad)
  have dv : p^e ∣ p^B*(b*p^f) := by
    rw [mul_left_comm,← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ le) _
  obtain ⟨t,h⟩ := dv
  rw [mul_comm (p^e) t] at h
  refine ⟨t,?_,h⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pr.pos e)
  rw [← h,mul_assoc]
  exact Nat.mul_le_mul_left _ hi

lemma compare_scaled (pr : p.Prime) (co : Q.Coprime p) (cap : p^B*u< Q)
    {y z : ℕ} (same : y ≡ z [MOD Q]) (w : p^e ≡ p^f [MOD Q])
    (a : ∃ t : ℕ, t≤ p^B*u ∧ p^B*y=t*p^e)
    (b : ∃ t : ℕ, t≤ p^B*u ∧ p^B*z=t*p^f) : y*p^f=z*p^e := by
  obtain ⟨i,hi,x⟩ := a
  obtain ⟨j,hj,r⟩ := b
  have c := same.mul_left (p^B)
  rw [x,r,mul_comm i,mul_comm j] at c
  have h : i ≡ j [MOD Q] :=
    Nat.ModEq.cancel_left_of_coprime (co.pow_right e) (c.trans (w.symm.mul_right j))
  have ij : i=j := by
    change i%Q=j%Q at h
    rwa [Nat.mod_eq_of_lt (hi.trans_lt cap),Nat.mod_eq_of_lt (hj.trans_lt cap)] at h
  apply Nat.eq_of_mul_eq_mul_left (pow_pos pr.pos B)
  rw [← mul_assoc,← mul_assoc,x,r,ij,mul_assoc,mul_assoc,mul_comm (p^e)]

lemma peel (pr : p.Prime) (ha : a.Coprime p) (hb : b.Coprime p)
    (eq : a*p^e=b*p^f) : a=b ∧ e=f := by
  have v := congrArg (fun n : ℕ => n.factorization p) eq
  simp only [Nat.factorization_mul_apply_of_coprime (ha.pow_right e),
    Nat.factorization_mul_apply_of_coprime (hb.pow_right f),
    Nat.factorization_eq_zero_of_not_dvd (pr.coprime_iff_not_dvd.mp ha.symm),
    Nat.factorization_eq_zero_of_not_dvd (pr.coprime_iff_not_dvd.mp hb.symm),
    Nat.factorization_pow_self pr,zero_add] at v
  rw [v] at eq
  exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos pr.pos f) eq,v⟩

#print axioms compare_scaled
#print axioms peel

end
end SigmaFrequentBase

/-! Recognize a simple row by bounded divisors and propagate residue agreement across it. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p a b e f m n k d B L R Q u v N : ℕ}

def Simple (p B x : ℕ) :=
  ∃ a r : ℕ, 0< a ∧ a≤ B ∧ r.Prime ∧ B< r ∧ p< r ∧ x=a*r

def weight (p B : ℕ) := p^B*B.factorial

lemma no_big (pr : p.Prime) (h : Simple p B m) : ¬ p^B ∣ m := by
  obtain ⟨a,r,ap,ab,rp,_,hr,rfl⟩ := h
  intro dv
  have co := ((Nat.coprime_primes pr rp).mpr hr.ne).pow_left B
  have u := Nat.le_of_dvd ap (co.dvd_of_dvd_mul_right dv)
  exact Nat.lt_two_pow_self.not_ge ((Nat.pow_le_pow_left pr.two_le _).trans (u.trans ab))

lemma mark (pr : p.Prime) (h : Simple p B m) (dv : p^B ∣ n)
    (w : m ≡ n [MOD weight p B*R]) : False := by
  have t := w.of_dvd (show p^B ∣ weight p B*R from
    dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  exact no_big pr h (Nat.modEq_zero_iff_dvd.mp (t.trans (Nat.modEq_zero_iff_dvd.mpr dv)))

lemma same_cofactor {q r : ℕ} (ap : 0< a) (bp : 0< b) (ab : a≤ B) (bb : b≤ B)
    (qp : q.Prime) (rp : r.Prime) (qb : B< q) (rb : B< r)
    (v : a*q ≡ b*r [MOD weight p B*R]) : a=b := by
  have aux (c d t z : ℕ) (cp : 0< c) (cb : c≤ B) (tp : t.Prime) (tb : B< t)
      (w : c*z ≡ d*t [MOD weight p B*R]) : c ∣ d := by
    have dv := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial cp cb) (p^B)) R
    have h := w.symm.of_dvd dv
    have co := (tp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt cp (cb.trans_lt tb))).symm
    exact co.dvd_of_dvd_mul_right (Nat.modEq_zero_iff_dvd.mp
      (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..))))
  exact Nat.dvd_antisymm (aux a b r q ap ab rp rb v) (aux b a q r bp bb qp qb v.symm)

lemma sigma_simple (ap : 0< a) (ab : a≤ B) (rp : p.Prime) (bp : B< p) :
    σ 1 (a*p)=σ 1 a*(p+1) := by
  have co := (rp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ap (ab.trans_lt bp))).symm
  have h : σ 1 p=p+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) rp
  rw [isMultiplicative_sigma.map_mul_of_coprime co,h]

lemma simple_next (x : Simple p B m) (y : Simple p B n) (w : m ≡ n [MOD weight p B*R]) :
    σ 1 m ≡ σ 1 n [MOD R] := by
  obtain ⟨a,q,ap,ab,qp,qb,_,rfl⟩ := x
  obtain ⟨b,r,bp,bb,rp,rb,_,rfl⟩ := y
  have h := same_cofactor ap bp ab bb qp rp qb rb w
  subst b
  have t : a*R ∣ weight p B*R :=
    Nat.mul_dvd_mul_right (dvd_mul_of_dvd_right (Nat.dvd_factorial ap ab) _) _
  have v := Nat.ModEq.mul_left_cancel' ap.ne' (w.of_dvd t)
  rw [sigma_simple ap ab qp qb,sigma_simple ap ab rp rb]
  exact (v.add_right 1).mul_left _

end
end SigmaFrequentBase

/-! Synchronization through simple rows until the next large power. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p a b e f m n k d B L R Q u v N : ℕ}

inductive Path (p B : ℕ) : ℕ → ℕ → ℕ → Prop where
  | stop {x L : ℕ} : p^B ∣ x → Path p B L x x
  | step {x y z L : ℕ} : Simple p B x → y+1=σ 1 x → Path p B L y z → Path p B (L+1) x z

lemma Path.sync (pr : p.Prime) (g : Path p B L m u) (h : Path p B L n v)
    (eq : m ≡ n [MOD (weight p B)^(L+1)*Q]) : u ≡ v [MOD Q] := by
  induction g generalizing n with
  | @stop x l dv =>
    cases h with
    | stop => exact eq.of_dvd (dvd_mul_left ..)
    | @step y z w t s a k =>
      rw [pow_succ',mul_assoc] at eq
      exact (mark pr s dv eq.symm).elim
  | @step x y z l s a g ih =>
    rw [pow_succ',mul_assoc] at eq
    cases h with
    | stop dv => exact (mark pr s dv eq).elim
    | step t b k =>
      have e := simple_next s t eq
      rw [← a,← b] at e
      exact ih k (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) e)

lemma Path.more (g : Path p B L m u) : Path p B (L+1) m u := by
  induction g with
  | stop h => exact .stop h
  | step s a _ ih => exact .step s a ih

lemma Path.weaken (g : Path p B L m u) (le : L≤ k) : Path p B k m u := by
  induction k, le using Nat.le_induction with
  | base => exact g
  | succ n _ ih => exact ih.more

lemma Path.from_rows {x : ℕ → ℕ} (edges : ∀ i, x (i+1)+1=σ 1 (x i)) {a b : ℕ}
    (ab : a≤ b) (endp : p^B ∣ x b) (inside : ∀ i, a≤ i → i< b → Simple p B (x i)) :
    Path p B (b-a) (x a) (x b) := by
  induction ab using Nat.decreasingInduction with
  | self => exact .stop endp
  | of_succ n hn ih =>
    rw [show b-n=b-(n+1)+1 by omega]
    exact .step (inside n le_rfl hn) (edges n) (ih (fun i hi => inside i (by omega)))

#print axioms Path.sync
#print axioms Path.from_rows

end
end SigmaFrequentBase

/-! A bounded interval ending at a large power determines the next coefficient and exponent increment. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p B L U Q d N : ℕ} {u e z : ℕ → ℕ}

structure Track (p B L U : ℕ) (u e z : ℕ → ℕ) : Prop where
  pr : p.Prime
  pos : ∀ i, 0< u i
  bound : ∀ i, u i≤ B
  cop : ∀ i, (u i).Coprime p
  inc : StrictMono (fun i => u i*p^e i)
  step : ∀ i, z i+1=σ 1 (u i*p^e i)
  succ : ∀ i, Simple p B (z i)
  index : ∀ i, i≤ z i
  path : ∀ i, Path p B L (z i) (u (i+1)*p^e (i+1))
  rate : ∀ i, u (i+1)*p^e (i+1) ≤ U*p^e i

def scale (p B L Q : ℕ) := weight p B ^ (L+1)*Q

lemma Track.force (s : Track p B L U u e z) (cap : p^B*U< Q) (co : Q.Coprime p)
    (period : ∀ i j : ℕ, e i ≡ e j [MOD d] →
      p^e i ≡ p^e j [MOD (p-1)*scale p B L Q]) : Determined u e d := by
  intro i j h m
  have w := period i j m
  have pwr : p^e i ≡ p^e j [MOD Q] :=
    w.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left ..) _)
  have g := sigma_agree s.pr (s.cop i) w
  rw [← s.step i,h,← s.step j] at g
  have a := (s.path i).sync s.pr (s.path j) (Q:=Q) (Nat.ModEq.add_right_cancel
    (Nat.ModEq.refl 1) g)
  have packet (t : ℕ) :
      ∃ r : ℕ, r≤ p^B*U ∧ p^B*(u (t+1)*p^e (t+1))=r*p^e t := by
    apply scaled s.pr (s.bound _) _ (s.rate t)
    exact (Nat.le_mul_of_pos_left _ (s.pos t)).trans (s.inc (Nat.lt_succ_self t)).le
  have eq := compare_scaled s.pr co cap a pwr (packet i) (packet j)
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add] at eq
  exact peel s.pr (s.cop _) (s.cop _) eq

theorem threshold (p B L U : ℕ) (pr : p.Prime) :
    ∃ N : ℕ, ∀ u e z : ℕ → ℕ, Track p B L U u e z → (∀ i, N≤ e i) → False := by
  let Q := p*(p^B*U)+1
  have pp := pr.pos
  have cap : p^B*U< Q := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ pp)
  have co : Q.Coprime p := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    have d := Nat.dvd_sub dv (dvd_mul_right p (p^B*U))
    unfold Q at d
    rw [Nat.add_sub_cancel_left] at d
    exact pr.not_dvd_one d
  have wp : 0< weight p B := Nat.mul_pos (pow_pos pp _) (Nat.factorial_pos _)
  have pos : 0<(p-1)*scale p B L Q :=
    Nat.mul_pos (Nat.sub_pos_of_lt pr.one_lt) (Nat.mul_pos (pow_pos wp _) (Nat.succ_pos _))
  obtain ⟨N,d,dp,rep⟩ := power_period p pos
  refine ⟨N,?_⟩
  intro u e z s big
  have f := s.force (d:=d) cap co (fun i j => rep _ _ (big i) (big j))
  apply reject pr f dp s.bound s.cop s.inc
  intro i
  obtain ⟨a,r,ap,ab,rp,rb,rh,ez⟩ := s.succ i
  exact ⟨a,r,ap,ab,rp,rb,rh,ez ▸ s.index i,ez ▸ s.step i⟩

#print axioms Track.force
#print axioms threshold

end
end SigmaFrequentBase

/-! Bounded cofactors control growth independently of the prime and exponent. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}

structure System (B : ℕ) (x c p e : ℕ → ℕ) : Prop where
  inc : StrictMono x
  edge : ∀ i, x (i+1)+1=σ 1 (x i)
  fact : ∀ i, x i=c i*p i^e i
  pos : ∀ i, 0< c i
  bound : ∀ i, c i≤ B
  pr : ∀ i, (p i).Prime
  co : ∀ i, (c i).Coprime (p i)
  exp : ∀ i, 0< e i

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262853
theorem sigma_sq_bound (u : ℕ) : σ 1 u ≤ u^2 := by
  have sub : u.divisors ⊆ Icc 1 u :=
    fun _ hp => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp, Nat.divisor_le hp⟩
  have cnt := card_le_card sub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at cnt
  rw [sigma_one_apply, pow_two]
  have h := sum_le_card_nsmul u.divisors id u fun _ hp => Nat.divisor_le hp
  simpa only [id, smul_eq_mul] using le_trans h (show u.divisors.card • u ≤ u*u by
    simpa only [smul_eq_mul] using Nat.mul_le_mul_right u cnt)

lemma geometric_le {p : ℕ} (pr : p.Prime) (e : ℕ) : σ 1 (p^e)≤2*p^e := by
  have bound : p≤2*(p-1) := by have := pr.two_le; omega
  have h := geom pr e
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt pr.one_lt)
  calc
    _ ≤ p^(e+1) := by omega
    _ = p^e*p := pow_succ ..
    _ ≤ p^e*(2*(p-1)) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

theorem System.rate (s : System B x c p e) (i : ℕ) : x (i+1) ≤ 2*B*x i := by
  calc
    _ ≤ x (i+1)+1 := Nat.le_succ _
    _ = σ 1 (c i)*σ 1 (p i^e i) := by
      rw [s.edge,s.fact,isMultiplicative_sigma.map_mul_of_coprime ((s.co i).pow_right _)]
    _ ≤ (B*c i)*(2*p i^e i) := Nat.mul_le_mul
      ((sigma_sq_bound _).trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ (s.bound i)))
      (geometric_le (s.pr i) _)
    _ = _ := by rw [s.fact]; ring

lemma System.window (s : System B x c p e) (hj : j≤ i+L) :
    x j ≤ ((2*B)^L*B)*p i^e i := by
  have u (l : ℕ) : x (i+l)≤(2*B)^l*x i := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',mul_assoc]
      exact (s.rate (i+l)).trans (Nat.mul_le_mul_left _ ih)
  apply (s.inc.monotone hj).trans
  apply (u L).trans
  rw [s.fact,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (s.bound _))

#print axioms System.window

end
end SigmaFrequentBase

/-! Large powers cannot have the same base at consecutive indices once the cofactor is small. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}

theorem System.separate (s : System B x c p e) (h : p i=q)
    (big : B^2+q≤ e i) (next_dvd : q^(B^2+q) ∣ x (i+1)) : False := by
  have pr : q.Prime := h ▸ s.pr i
  have y : (q-1)+σ 1 (c i)+x (i+1)*(q-1)=σ 1 (c i)*q^(e i+1) := by
    have f := s.edge i
    rw [s.fact i,isMultiplicative_sigma.map_mul_of_coprime ((s.co i).pow_right _),h] at f
    rw [← geom pr (e i),mul_add,mul_one,← mul_assoc,← f]
    ring
  have d : q^(B^2+q) ∣ (q-1)+σ 1 (c i) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left next_dvd (q-1))).mpr
    rw [y]
    exact dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _
  have sp := sigma_pos 1 _ (s.pos i).ne'
  have bd := Nat.le_of_dvd (by omega) d
  have u : B^2+q< q^(B^2+q) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left pr.two_le _)
  have t := (sigma_sq_bound (c i)).trans (Nat.pow_le_pow_left (s.bound i) 2)
  omega

def Late (B q N a : ℕ) (x p e : ℕ → ℕ) :=
  ∀ i≥ a, (e i=1 → Simple q B (x i)) ∧ (2≤ e i → p i=q ∧ N≤ e i)

lemma System.late (s : System B x c p e) (N a : ℕ) (pr : q.Prime)
    (fixed : ∀ i≥ a, 2≤ e i → p i=q) :
    ∃ b≥ a, Late B q N b x p e := by
  refine ⟨a+B*(B+q+q^N)+1,by omega,?_⟩
  intro i hi
  have y : i≤ x i := s.inc.id_le i
  have big : B+q+q^N< p i^e i := by
    by_contra! lt
    have v := Nat.mul_le_mul (s.bound i) lt
    rw [← s.fact] at v
    omega
  constructor
  · intro one
    rw [one,pow_one] at big
    exact ⟨_,_,s.pos i,s.bound i,s.pr i,by omega,by omega,by rw [s.fact,one,pow_one]⟩
  intro h
  have hp := fixed i (by omega) h
  rw [hp] at big
  refine ⟨hp,?_⟩
  by_contra! ne
  have := Nat.pow_le_pow_right pr.pos ne.le
  omega

lemma Late.high (s : System B x c p e) (t : Late B q N a x p e) (hi : a≤ i)
    (h : 2≤ e i) (l : L≤ N) : q^L ∣ x i := by
  obtain ⟨g,w⟩ := (t i hi).2 h
  rw [s.fact,g]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (l.trans w)) _

#print axioms System.separate
#print axioms System.late

end
end SigmaFrequentBase

/-! Consecutive marked positions in a tail with bounded gaps. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}

def Dense (e : ℕ → ℕ) (a L : ℕ) :=
  ∀ i≥ a, ∃ j> i, j≤ i+L ∧ 2≤ e j

lemma Dense.later (h : Dense e a L) (le : a≤ b) : Dense e b L :=
  fun i hi => h i (le.trans hi)

structure Listing (e t : ℕ → ℕ) (a L : ℕ) : Prop where
  lo : ∀ i, a≤ t i
  inc : StrictMono t
  high : ∀ i, 2≤ e (t i)
  gap : ∀ i, t (i+1)≤ t i+L
  mid : ∀ i j, t i< j → j< t (i+1) → e j<2

lemma Dense.listing (h : Dense e a L) : ∃ t, Listing e t a L := by
  have f (i : ℕ) := h (max a i) (le_max_left ..)
  let g (i : ℕ) := Nat.find (f i)
  have spec (i : ℕ) : max a i< g i ∧ g i≤ max a i+L ∧ 2≤ e (g i) :=
    Nat.find_spec (f i)
  let t (i : ℕ) := g^[i+1] a
  have succ (i : ℕ) : t (i+1)=g (t i) := Function.iterate_succ_apply' ..
  have u (i : ℕ) : a≤ t i ∧ 2≤ e (t i) := by
    unfold t
    rw [Function.iterate_succ_apply']
    exact ⟨(le_max_left ..).trans (spec _).1.le,(spec _).2.2⟩
  refine ⟨t,fun i => (u i).1,strictMono_nat_of_lt_succ (fun i => ?_),
    fun i => (u i).2,fun i => ?_,?_⟩
  · rw [succ]
    exact (le_max_right ..).trans_lt (spec _).1
  · rw [succ]
    simpa only [max_eq_right (u i).1] using (spec (t i)).2.1
  intro i j ij hj
  rw [succ] at hj
  by_contra! he
  have r := Nat.find_min (f (t i)) hj
  exact r ⟨by rw [max_eq_right (u i).1]; exact ij,
    hj.le.trans (spec (t i)).2.1,he⟩

lemma Listing.covers {t : ℕ → ℕ} (w : Listing e t a L) (h : t 0≤ i) (v : 2≤ e i) :
    ∃ k, t k=i := by
  have ex : ∃ n, i< t n := ⟨i+1,lt_of_lt_of_le (Nat.lt_succ_self _) (w.inc.id_le _)⟩
  have q := Nat.find_spec ex
  have n : Nat.find ex≠0 := by intro z; rw [z] at q; omega
  let k := Nat.find ex-1
  have u : t k≤ i := le_of_not_gt (Nat.find_min ex (by unfold k; omega))
  refine ⟨k,u.eq_or_lt.resolve_right ?_⟩
  intro lt
  exact v.not_gt (w.mid k i lt (by rw [show k+1=Nat.find ex by unfold k; omega]; exact q))

#print axioms Dense.listing
#print axioms Listing.covers

end
end SigmaFrequentBase

/-! An increasing sigma orbit with bounded cofactors cannot have frequent higher powers of a single fixed base. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}

theorem System.fixed_stop (s : System B x c p e) (pr : q.Prime)
    (fixed : ∀ i≥ a, 2≤ e i → p i=q) (dense : Dense e a L) : False := by
  let U := (2*B)^L*B
  obtain ⟨N,bad⟩ := threshold q B L U pr
  let H := B^2+q+B+N
  obtain ⟨b,hb,v⟩ := s.late H a pr fixed
  obtain ⟨t,w⟩ := (dense.later hb).listing
  have at_t (i : ℕ) := (v _ (w.lo i)).2 (w.high i)
  have form (i : ℕ) : x (t i)=c (t i)*q^e (t i) := by rw [s.fact,(at_t i).1]
  have low (i : ℕ) : Simple q B (x (t i+1)) := by
    have h : b≤ t i+1 := (w.lo i).trans (Nat.le_succ _)
    apply (v _ h).1
    have pos := s.exp (t i+1)
    by_contra ne
    exact s.separate (at_t i).1 ((show B^2+q≤ H by unfold H; omega).trans (at_t i).2)
      (v.high s h (by omega) (by unfold H; omega))
  apply bad (fun i => c (t i)) (fun i => e (t i)) (fun i => x (t i+1))
  · refine ⟨pr,fun i => s.pos _,fun i => s.bound _,?_,?_,?_,low,?_,?_,?_⟩
    · intro i
      rw [← (at_t i).1]
      exact s.co _
    · intro i j ij
      simpa only [form] using s.inc (w.inc ij)
    · intro i
      rw [s.edge,form]
    · intro i
      exact ((w.inc.id_le i).trans (Nat.le_succ _)).trans (s.inc.id_le _)
    · intro i
      have big := v.high s (w.lo (i+1)) (w.high (i+1)) (by unfold H; omega : B≤ H)
      have h := w.inc (Nat.lt_succ_self i)
      have run : Path q B (t (i+1)-(t i+1)) (x (t i+1)) (x (t (i+1))) := by
        apply Path.from_rows s.edge h big
        intro j lo hi
        have ep := s.exp j
        have lt := w.mid i j lo hi
        exact (v j ((w.lo i).trans (by omega))).1 (by omega)
      rw [← form]
      have := w.gap i
      exact run.weaken (by omega)
    · intro i
      have rate := s.window (w.gap i)
      rw [(at_t i).1,form] at rate
      exact rate
  intro i
  exact (show N≤ H by unfold H; omega).trans (at_t i).2

#print axioms System.fixed_stop

end
end SigmaFrequentBase

/-! Handling pure prime powers in an arbitrary increasing sigma orbit. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

lemma pure_formula (pr : q.Prime) (a : ℕ) :
    σ 1 (q^(a+1))=q*σ 1 (q^a)+1 := by
  rw [sigma_one_apply_prime_pow pr,sigma_one_apply_prime_pow pr,sum_range_succ',mul_sum]
  simp only [pow_succ',pow_zero]

lemma System.pure (s : System B x c p e) (h : c i=1) :
    x (i+1)=p i*σ 1 (p i^(e i-1)) := by
  have he : e i-1+1=e i := Nat.sub_add_cancel (s.exp i)
  have y := pure_formula (s.pr i) (e i-1)
  rw [he] at y
  have z := s.edge i
  rw [s.fact i,h,one_mul,y] at z
  exact Nat.add_right_cancel z

lemma System.low_gt (s : System B x c p e) (h : e i=1) : 1< c i := by
  by_contra! bad
  have z := s.pos i
  have t := s.pure (by omega : c i=1)
  have inc := s.inc (Nat.lt_succ_self i)
  rw [h] at t
  have eq := s.fact i
  rw [h,show c i=1 by omega] at eq
  simp at t eq
  exact inc.ne (eq.trans t.symm)

lemma System.pure_base (s : System B x c p e) (h : c i=1) : p i≤ B := by
  by_contra! big
  have q := s.pr i
  have co := q.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (s.pos (i+1)) ((s.bound _).trans_lt big))
  have w := s.pure h
  rw [s.fact (i+1)] at w
  have d : p i ∣ c (i+1)*p (i+1)^e (i+1) := by rw [w]; exact dvd_mul_right ..
  have ep := (Nat.prime_dvd_prime_iff_eq q (s.pr (i+1))).mp
    (q.dvd_of_dvd_pow (co.dvd_of_dvd_mul_left d))
  rw [← ep] at w
  have less : e (i+1)≤1 := by
    by_contra! he
    have dv : p i*p i ∣ p i*σ 1 (p i^(e i-1)) := by
      rw [← w,← pow_two]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ he) _
    have vd := (Nat.mul_dvd_mul_iff_left q.pos).mp dv
    have z := geom q (e i-1)
    have u := dvd_pow_self (p i) (Nat.succ_ne_zero (e i-1))
    rw [← z] at u
    exact q.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left vd _)).mpr u)
  have ne : e i≠1 := fun v => (s.low_gt v).ne h.symm
  have high : 2≤ e i := by have := s.exp i; omega
  have le := s.inc (Nat.lt_succ_self i)
  rw [s.fact i,s.fact (i+1),← ep,h,one_mul,show e (i+1)=1 by have := s.exp (i+1); omega,
    pow_one] at le
  have k := Nat.pow_le_pow_right q.pos high
  rw [pow_two] at k
  exact le.not_ge ((Nat.mul_le_mul_right _ ((s.bound _).trans big.le)).trans k)

#print axioms System.pure
#print axioms System.pure_base
end
end SigmaFrequentBase

/-! Start a geometric interval at any row, including a pure prime power. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

def degree (c e : ℕ) := if c=1 then e-1 else e

lemma grow_arc {S w A A' M P Q Z : ℕ} (v : Arc S w A M P Q Z) (d : A≤ A') :
    Arc S w A' M P Q Z :=
  ⟨v.mp,v.qp,v.lo,v.mb.trans d,v.pb.trans (Nat.pow_le_pow_left d 2),v.zb,v.eqn⟩

lemma System.start (s : System B x c p e) (i : ℕ) :
    ∃ M P Q Z, Arc (σ 1 (p i^degree (c i) (e i))) (x (i+1)) (3*B) M P Q Z := by
  by_cases h : c i=1
  · have v := s.pure h
    have b := s.pure_base h
    have pb := (s.pr i).two_le
    refine ⟨3,3*p i,1,1,by decide,by decide,by omega,by omega,?_,by omega,?_⟩
    · exact Nat.le_trans (by omega : 3*p i≤3*B) (Nat.le_self_pow (by decide) _)
    rw [v]
    simp only [degree,h,↓reduceIte]
    ring
  have gt : 1< c i := by have := s.pos i; omega
  have u := begin_at gt (s.co i) ((s.fact i) ▸ s.edge i :
    x (i+1)+1=σ 1 (c i*p i^e i))
  simp only [degree,h,↓reduceIte]
  exact ⟨_,_,_,_,grow_arc u ((s.bound i).trans (by omega))⟩

lemma System.simple (s : System B x c p e) (h : e i=1) : SimpleRow (x i) (c i) :=
  ⟨s.low_gt h,p i,s.pr i,s.co i,by rw [s.fact,h,pow_one]⟩

lemma System.walk (s : System B x c p e) (ij : i< j) (mid : ∀ l, i< l → l< j → e l=1) :
    ∃ M P Q Z, Arc (σ 1 (p i^degree (c i) (e i))) (x j) ((3*B)^(j-i)) M P Q Z := by
  induction j,ij using Nat.le_induction with
  | base =>
    rw [show i.succ-i=1 by omega,pow_one]
    exact s.start i
  | succ n hn ih =>
    obtain ⟨M,P,Q,Z,h⟩ := ih (fun l il ln => mid l il (by omega))
    obtain ⟨hc,r,pr,co,eq⟩ := s.simple (mid n hn (Nat.lt_succ_self _))
    have u := h.next hc pr co eq (s.edge n)
    rw [show n+1-i=n-i+1 by omega,pow_succ]
    exact ⟨_,_,_,_,grow_arc u (Nat.mul_le_mul_left _ ((s.bound _).trans (by omega)))⟩

#print axioms System.start
#print axioms System.walk
end
end SigmaFrequentBase

/-! Two high exponents of total at least five in a bounded interval must eventually have the same prime base. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

lemma System.late_pure (s : System B x c p e) (hi : B^3< i) (z : c i=1) : 4≤ e i := by
  by_contra! bad
  have v : i≤ x i := s.inc.id_le i
  rw [s.fact,z,one_mul] at v
  exact hi.not_ge (v.trans ((Nat.pow_le_pow_right (s.pr i).pos
    (by omega : e i≤3)).trans (Nat.pow_le_pow_left (s.pure_base z) 3)))

lemma System.head_le (s : System B x c p e) (i : ℕ) :
    x i ≤ B*p i^degree (c i) (e i) := by
  rw [s.fact,degree]
  by_cases z : c i=1
  · have h := s.exp i
    simp only [z,↓reduceIte,one_mul]
    have v : p i^e i=p i*p i^(e i-1) := by rw [← pow_succ',Nat.sub_add_cancel h]
    exact v.trans_le (Nat.mul_le_mul_right _ (s.pure_base z))
  simp only [z,↓reduceIte]
  exact Nat.mul_le_mul_right _ (s.bound i)

theorem System.cross (s : System B x c p e) (L : ℕ) :
    ∃ N : ℕ, ∀ i j : ℕ, N< i → i< j → j≤ i+L → 2≤ e i → 2≤ e j → 5≤ e i+e j →
      (∀ l, i< l → l< j → e l=1) → p i=p j := by
  obtain ⟨C,_,h⟩ := all_exponents
  let W := (3*B)^L*B
  refine ⟨B^3+B*(2*W)^C,?_⟩
  intro i j hi ij ijL ei ej sum mid
  by_contra ne
  let d := degree (c i) (e i)
  have u : 2≤ d ∧ (3≤ d ∨ 3≤ e j) := by
    by_cases z : c i=1
    · have k := s.late_pure (by omega : B^3< i) z
      simp only [d,degree,z,↓reduceIte]
      omega
    simp only [d,degree,z,↓reduceIte]
    omega
  obtain ⟨M,P,Q,Z,r⟩ := s.walk ij mid
  let A := (3*B)^(j-i)
  have bp := (s.pos i).trans_le (s.bound i)
  have le : A*c j≤ W := Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity)
    (by omega : j-i≤ L)) (s.bound j)
  have cj := s.pos j
  have qp := (s.pr j).pos
  have low := arc_pair r qp (s.fact j) ej u.2
  have z := h d (p i) _ A _ _ _ _ (A*c j) (p j^(e j-1)) (c j*p j) u.1 (s.pr i) r
    (Nat.le_mul_of_pos_right _ cj) (Nat.mul_pos cj qp) (pow_pos qp _) (by
      rw [s.fact j,mul_assoc,← pow_succ',Nat.sub_add_cancel (s.exp j)])
    ⟨e j-1,pow_dvd_pow_of_dvd (dvd_mul_left _ _) _⟩ low
  have sm := z (by
    intro he
    rw [s.fact j] at he
    exact (Shift.cancel (s.pr i) (s.pr j) ne he r.mp cj).trans (Nat.mul_le_mul_right _ r.mb))
  have b := sm.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) C)
  have upper := ((show i≤ x i from s.inc.id_le i).trans (s.head_le i)).trans
    (Nat.mul_le_mul_left _ b)
  omega

#print axioms System.late_pure
#print axioms System.cross
end
end SigmaFrequentBase

/-! The exceptional pair of squares cannot be followed closely by another higher power. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

lemma System.sq (s : System B x c p e) (hi : B^3< i) (u : e i=2) :
    SquareRow (x i) (c i) (p i) := by
  have t := s.pos i
  have v := s.late_pure hi
  refine ⟨by omega,s.pr i,s.co i,?_⟩
  rw [s.fact,u]

lemma System.three_twos (s : System B x c p e) (L : ℕ) :
    ∃ N : ℕ, ∀ i j k : ℕ, N< i → i< j → j< k → k≤ i+2*L → e i=2 → e j=2 → e k=2 →
      (∀ l, i< l → l< k → l≠j → e l=1) → False := by
  obtain ⟨C,_,t⟩ := SigmaVojta.triple
  refine ⟨B^3+(2*B^(2*L+1))^C,?_⟩
  intro i j k hi ij jk kl u v w g
  have h := t x c s.edge i j k (p i) (p j) (p k) ij jk
    (s.sq (by omega) u) (s.sq (by omega) v) (s.sq (by omega) w)
    (fun l il lk ne => s.simple (g l il lk ne))
  have bp := (s.pos i).trans_le (s.bound i)
  have le : (∏ l ∈ Ico i (k+1),c l)≤ B^(2*L+1) := by
    calc
      _ ≤ ∏ _l ∈ Ico i (k+1),B := by gcongr with l; exact s.bound l
      _ = B^(k+1-i) := by rw [prod_const,Nat.card_Ico]
      _ ≤ _ := Nat.pow_le_pow_right bp (by omega)
  have u' := (show j≤ x j from s.inc.id_le j).trans (h.trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) C))
  omega

lemma System.square_jump (s : System B x c p e) (hj : j≤ i+L) (u : e i=2) (v : 3≤ e j)
    (eq : p i=p j) : i≤ B*((2*B)^L*B)^2 := by
  have hp := (s.pr i).pos
  have l := s.window hj
  rw [u] at l
  have a : p i*(p i)^2≤ x j := by
    rw [s.fact j,eq,← pow_succ']
    exact (Nat.pow_le_pow_right (s.pr j).pos v).trans (Nat.le_mul_of_pos_left _ (s.pos j))
  have h := Nat.le_of_mul_le_mul_right (a.trans l) (pow_pos hp _)
  have w : i≤ x i := s.inc.id_le i
  rw [s.fact,u] at w
  exact w.trans (Nat.mul_le_mul (s.bound _) (Nat.pow_le_pow_left h 2))

#print axioms System.three_twos
#print axioms System.square_jump
end
end SigmaFrequentBase

/-! An arbitrary increasing orbit with a bounded cofactor has arbitrarily long simple intervals. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

lemma Listing.one (s : System B x c p e) (w : Listing e t a L) (i j : ℕ)
    (lo : t i< j) (hi : j< t (i+1)) : e j=1 := by
  have := w.mid i j lo hi
  have := s.exp j
  omega

theorem System.no_dense (s : System B x c p e) (a L : ℕ) : ¬ Dense e a L := by
  intro d
  obtain ⟨N,cross⟩ := s.cross L
  obtain ⟨M,three⟩ := s.three_twos L
  let b := a+N+M+B*((2*B)^L*B)^2+1
  obtain ⟨t,w⟩ := (d.later (by unfold b; omega : a≤ b)).listing
  have step (i : ℕ) : p (t i)=p (t (i+1)) := by
    have hi := w.lo i
    unfold b at hi
    have ij : t i < t (i+1) := w.inc (Nat.lt_succ_self i)
    have jk : t (i+1) < t (i+1+1) := w.inc (Nat.lt_succ_self (i+1))
    have ei := w.high i
    have ej := w.high (i+1)
    have ek := w.high (i+1+1)
    have g := w.gap i
    have h := w.gap (i+1)
    by_cases sum : 5≤ e (t i)+e (t (i+1))
    · exact cross _ _ (by omega) ij g ei ej sum (w.one s i)
    have a2 : e (t i)=2 := by omega
    have b2 : e (t (i+1))=2 := by omega
    exfalso
    by_cases c2 : e (t (i+1+1))=2
    · apply three _ _ _ (by omega) ij jk (by omega) a2 b2 c2
      intro l il lk ne
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact w.one s i l il lt
      exact w.one s (i+1) l lt lk
    have eq := cross _ _ (by omega) jk h ej ek (by omega) (w.one s (i+1))
    have up := s.square_jump h b2 (by omega) eq
    omega
  have eq (i : ℕ) : p (t i)=p (t 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (step i).symm.trans ih
  apply s.fixed_stop (s.pr (t 0)) _ (d.later ((show a≤ b by unfold b; omega).trans (w.lo 0)))
  intro i hi high
  obtain ⟨k,rfl⟩ := w.covers hi high
  exact eq k

theorem System.long (s : System B x c p e) (L T : ℕ) :
    ∃ b> T, ∀ j< L, e (b+j)=1 := by
  by_contra! bad
  apply s.no_dense T L
  intro i hi
  obtain ⟨j,hj,ne⟩ := bad (i+1) (by omega)
  have ep := s.exp (i+1+j)
  exact ⟨i+1+j,by omega,by omega,by omega⟩

#print axioms System.no_dense
#print axioms System.long
end
end SigmaFrequentBase

/-! A residue-free dichotomy for the original sigma iteration. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

def Represented (B n : ℕ) : Prop :=
  ∃ c p e : ℕ, 0< c ∧ c≤ B ∧ p.Prime ∧ c.Coprime p ∧ 0< e ∧ n=c*p^e

def Run (B R n : ℕ) : Prop :=
  ∃ c p : ℕ, 1< c ∧ c≤ B ∧ p.Prime ∧ R< p ∧ c.Coprime p ∧ n=c*p

theorem unrestricted (n : ℕ) (hn : 1< n) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, (x i).Prime) ∨
    (∀ B : ℕ, (∀ T : ℕ, ∃ i> T, ¬ Represented B (x i)) ∨
      (∀ L R T : ℕ, ∃ b> T, ∀ j< L, Run B R (x (b+j)))) := by
  intro x
  by_cases done : ∃ i, (x i).Prime
  · exact Or.inl done
  have np (i : ℕ) : ¬ (x i).Prime := fun h => done ⟨i,h⟩
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [step]
      exact ih.trans (Orbit.strict_step ih (np i))
  have inc : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact Orbit.strict_step (gt i) (np i)
  have edge (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (Nat.zero_lt_of_lt (gt i)).ne')]
  right
  intro B
  by_cases rep : ∀ T : ℕ, ∃ i> T, ¬ Represented B (x i)
  · exact Or.inl rep
  push Not at rep
  obtain ⟨A,h⟩ := rep
  let y := fun i => x (A+1+i)
  choose c p e data using fun i => (h (A+1+i) (by omega) : Represented B (y i))
  have s : System B y c p e := by
    refine ⟨fun _ _ l => inc (Nat.add_lt_add_left l _),fun i => ?_,
      fun i => (data i).2.2.2.2.2,fun i => (data i).1,fun i => (data i).2.1,
      fun i => (data i).2.2.1,fun i => (data i).2.2.2.1,fun i => (data i).2.2.2.2.1⟩
    unfold y
    rw [← Nat.add_assoc]
    exact edge _
  right
  intro L R T
  obtain ⟨b,hb,z⟩ := s.long L (T+B*R)
  refine ⟨A+1+b,by omega,?_⟩
  intro j hj
  rw [Nat.add_assoc]
  have f := s.fact (b+j)
  rw [z j hj,pow_one] at f
  refine ⟨_,_,s.low_gt (z j hj),s.bound _,s.pr _,?_,s.co _,f⟩
  by_contra! bad
  have u := Nat.mul_le_mul (s.bound (b+j)) bad
  have w : b+j≤ y (b+j) := s.inc.id_le _
  omega

#print axioms unrestricted
end
end SigmaFrequentBase
