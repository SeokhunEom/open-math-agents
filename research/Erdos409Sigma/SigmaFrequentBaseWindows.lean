import SigmaFrequentBaseAll

/-! Long simple intervals from finite patches. No hypothesis on the rest of the trajectory. -/

/-! A uniform bound on witnesses over a finite parameter set, and a short return to a prescribed phase. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p B d N a u t E F m : ℕ}

lemma cap_witness {P : ℕ → ℕ → Prop} (B : ℕ) (g : ∀ a≤ B, ∃ h, P a h) :
    ∃ H : ℕ, ∀ a≤ B, ∃ h≤ H, P a h := by
  have w : ∀ i : Fin (B+1), ∃ h, P i.val h := fun i => g i (Nat.le_of_lt_succ i.isLt)
  choose f hf using w
  refine ⟨univ.sup f,?_⟩
  intro a h
  let i : Fin (B+1) := ⟨a,Nat.lt_succ_of_le h⟩
  exact ⟨f i,le_sup (mem_univ i),hf i⟩

lemma phase (h : E ≡ F [MOD t]) (dp : 0< d) (N : ℕ) :
    ∃ k : ℕ, N≤ k ∧ k< N+d ∧ E+t*k ≡ F [MOD d] := by
  let b := (E/t+N)%d
  let r := (F/t + d - b)%d
  have bd : b< d := Nat.mod_lt _ dp
  have rd : r< d := Nat.mod_lt _ dp
  have w : E/t+N+r ≡ F/t [MOD d] := by
    have z := (Nat.mod_modEq (E/t+N) d).symm.add (Nat.mod_modEq (F/t + d - b) d)
    change E/t+N+r ≡ b+(F/t+d-b) [MOD d] at z
    rw [show b+(F/t+d-b)=F/t+d from Nat.add_sub_of_le (bd.le.trans (Nat.le_add_left d (F/t)))] at z
    exact z.trans (Nat.add_mod_right _ _)
  refine ⟨N+r,by omega,by omega,?_⟩
  have s := (w.mul_left t).add_left (E%t)
  rw [mul_add,mul_add,← add_assoc,← add_assoc,Nat.mod_add_div,
    show E%t=F%t from h,Nat.mod_add_div,add_assoc,← mul_add] at s
  exact s

lemma unit_phase (co : p.Coprime m) (r : E ≡ F [MOD m.totient]) :
    p^E ≡ p^F [MOD m] := by
  have z (n : ℕ) : p^n ≡ p^(n%m.totient) [MOD m] := by
    have f := ((Nat.ModEq.pow_totient co).pow (n/m.totient)).mul_left (p^(n%m.totient))
    rwa [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at f
  have h := z E
  rw [show E%m.totient=F%m.totient from r] at h
  exact h.trans (z F).symm

#print axioms phase
#print axioms unit_phase

end
end SigmaFrequentBase

/-! A progression of high powers with simple followers has bounded length, uniformly over initial exponents. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p B d N a u t E F m : ℕ}

def Follow (p B u E : ℕ) : Prop :=
  ∃ a r : ℕ, 0< a ∧ a≤ B ∧ r.Prime ∧ B< r ∧ p< r ∧ E≤ a*r ∧ a*r+1=σ 1 (u*p^E)

lemma one_class (pr : p.Prime) (cop : u.Coprime p) (tp : 0< t) (B a : ℕ) :
    ∃ H : ℕ, ∀ E : ℕ, E%t=a → ∃ k≤ H, ¬ Follow p B u (E+t*k) := by
  by_cases sample : ∃ F : ℕ, F%t=a ∧ Follow p B u F
  · obtain ⟨F,fa,v,r,_,_,rp,rb,hr,_,eq⟩ := sample
    let M := (p-1)*r
    have mp : 0< M := Nat.mul_pos (Nat.sub_pos_of_lt pr.one_lt) rp.pos
    have pc : p.Coprime M := Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_self_sub_right pr.pos).mpr (Nat.coprime_one_right _),
        (Nat.coprime_primes pr rp).mpr hr.ne⟩
    refine ⟨B*r+1+M.totient,?_⟩
    intro E ea
    obtain ⟨k,hk,kb,h⟩ := phase (show E ≡ F [MOD t] from ea.trans fa.symm)
      (Nat.totient_pos.mpr mp) (B*r+1)
    refine ⟨k,kb.le,?_⟩
    rintro ⟨c,q,cp,cb,qp,_,_,jb,jq⟩
    have w := sigma_agree pr cop (unit_phase pc h)
    rw [← eq,← jq] at w
    have g : c*q ≡ v*r [MOD r] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) w
    have dv := Nat.modEq_zero_iff_dvd.mp (g.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ..)))
    have co := rp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt cp (cb.trans_lt rb))
    have rq := (Nat.prime_dvd_prime_iff_eq rp qp).mp (co.dvd_of_dvd_mul_left dv)
    rw [← rq] at jb
    have big : B*r+1 ≤ E+t*k := hk.trans ((Nat.le_mul_of_pos_left _ tp).trans (Nat.le_add_left _ _))
    exact (Nat.not_succ_le_self _) (big.trans (jb.trans (Nat.mul_le_mul_right _ cb)))
  · refine ⟨0,?_⟩
    intro E ea
    refine ⟨0,le_rfl,?_⟩
    rw [mul_zero,add_zero]
    exact fun h => sample ⟨E,ea,h⟩

theorem forbid (pr : p.Prime) (cop : u.Coprime p) (tp : 0< t) (B : ℕ) :
    ∃ H : ℕ, ∀ E : ℕ, ∃ k≤ H, ¬ Follow p B u (E+t*k) := by
  obtain ⟨H,s⟩ := cap_witness t (P := fun a H =>
    ∀ E : ℕ, E%t=a → ∃ k≤ H, ¬ Follow p B u (E+t*k))
    (fun a _ => one_class pr cop tp B a)
  refine ⟨H,?_⟩
  intro E
  obtain ⟨h,hH,w⟩ := s (E%t) (Nat.mod_lt E tp).le
  obtain ⟨k,kh,no⟩ := w E rfl
  exact ⟨k,kh.trans hH,no⟩

#print axioms forbid

end
end SigmaFrequentBase

/-! Pigeonhole principle and synchronization on a finite sequence of marked rows. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p B L U Q d N M R H : ℕ} {u e z : ℕ → ℕ}

def Horizon (u e : ℕ → ℕ) (d N : ℕ) :=
  ∀ i j : ℕ, i< N → j< N → u i=u j → e i ≡ e j [MOD d] →
    u (i+1)=u (j+1) ∧ e (i+1)+e j=e (j+1)+e i

lemma Horizon.join (g : Horizon u e d N) {i j : ℕ} (same : u i=u j)
    (h : e i ≡ e j [MOD d]) (k : ℕ) (ik : i+k≤ N) (jk : j+k≤ N) :
    u (i+k)=u (j+k) ∧ e (i+k) ≡ e (j+k) [MOD d] ∧
      e (i+k)+e j=e (j+k)+e i := by
  induction k with
  | zero => exact ⟨same,h,add_comm ..⟩
  | succ k ih =>
    obtain ⟨x,y,z⟩ := ih (by omega) (by omega)
    obtain ⟨a,b⟩ := g (i+k) (j+k) (by omega) (by omega) x y
    refine ⟨a,Nat.ModEq.add_right_cancel y.symm ?_,?_⟩
    · exact congrArg (fun n : ℕ => n%d) b
    rw [← Nat.add_assoc,← Nat.add_assoc]
    omega

lemma short_loop (bound : ∀ i≤ (B+1)*d, u i≤ B) (dp : 0< d) (e : ℕ → ℕ) :
    ∃ i j : ℕ, i< j ∧ j≤ (B+1)*d ∧ u i=u j ∧ e i ≡ e j [MOD d] := by
  let col (i : Fin ((B+1)*d+1)) : Fin (B+1) × Fin d :=
    (⟨u i,Nat.lt_succ_of_le (bound i (Nat.le_of_lt_succ i.isLt))⟩,⟨e i%d,Nat.mod_lt _ dp⟩)
  obtain ⟨i,j,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by simp)
  have a : u i=u j := congrArg (fun v => v.1.val) h
  have b : e i ≡ e j [MOD d] := congrArg Fin.val (congrArg Prod.snd h)
  rcases lt_or_gt_of_ne ne with w|w
  · exact ⟨i,j,w,Nat.le_of_lt_succ j.isLt,a,b⟩
  exact ⟨j,i,w,Nat.le_of_lt_succ i.isLt,a.symm,b.symm⟩

lemma Horizon.run (g : Horizon u e d N) {i j : ℕ} (lt : i< j)
    (a : u i=u j) (b : e i ≡ e j [MOD d]) (eg : e i< e j)
    (k : ℕ) (bound : i+(j-i)*k≤ N) :
    u (i+(j-i)*k)=u i ∧ e (i+(j-i)*k)=e i+(e j-e i)*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm ((j-i)*k),← add_assoc,Nat.add_sub_of_le lt.le] at bound
    rw [Nat.mul_succ,Nat.mul_succ,add_comm ((j-i)*k),← add_assoc,Nat.add_sub_of_le lt.le]
    obtain ⟨x,y⟩ := ih (by omega)
    obtain ⟨w,_,r⟩ := g.join a b ((j-i)*k) (by omega) bound
    exact ⟨w.symm.trans x,by omega⟩

#print axioms Horizon.run

end
end SigmaFrequentBase

/-! Uniformly bound a nearly deterministic finite path by excluding exponent progressions with simple successors. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p B L U Q d N M R H : ℕ} {u e z : ℕ → ℕ}

def GapBound (p B U u H : ℕ) :=
  u.Coprime p → ∀ t : ℕ, 0< t → t≤ U → ∀ E : ℕ, ∃ k≤ H, ¬ Follow p B u (E+t*k)

lemma gaps (pr : p.Prime) (B U u : ℕ) : ∃ H, GapBound p B U u H := by
  by_cases co : u.Coprime p
  · let P (t h : ℕ) := 0< t → ∀ E : ℕ, ∃ k≤ h, ¬ Follow p B u (E+t*k)
    have all (t : ℕ) (_ : t≤ U) : ∃ h, P t h := by
      by_cases tp : 0< t
      · obtain ⟨h,g⟩ := forbid pr co tp B
        exact ⟨h,fun _ => g⟩
      exact ⟨0,fun h => (tp h).elim⟩
    obtain ⟨H,f⟩ := cap_witness U all
    refine ⟨H,?_⟩
    intro _ t tp tb E
    obtain ⟨h,hH,g⟩ := f t tb
    obtain ⟨k,kh,no⟩ := g tp E
    exact ⟨k,kh.trans hH,no⟩
  exact ⟨0,fun h => (co h).elim⟩

lemma no_words (pr : p.Prime) (B U d : ℕ) (dp : 0< d) :
    ∃ N : ℕ, ∀ u e : ℕ → ℕ, Horizon u e d N →
      (∀ i≤ N, u i≤ B ∧ (u i).Coprime p ∧ Follow p B (u i) (e i)) →
      (∀ i j : ℕ, i< j → j≤ N → u i=u j → e i< e j ∧ e j≤ e i + U*j) → False := by
  let M := (B+1)*d
  obtain ⟨H,f⟩ := cap_witness B (P:=GapBound p B (U*M))
    (fun u _ => gaps pr B (U*M) u)
  let N := M+M*H
  have mn : M≤ N := Nat.le_add_right M _
  refine ⟨N,?_⟩
  intro u e det data inc
  obtain ⟨i,j,lt,jb,same,r⟩ := short_loop (u:=u) (B:=B)
    (fun i hi => (data i (hi.trans mn)).1) dp e
  have ib : i≤ M := lt.le.trans jb
  obtain ⟨ub,co,_⟩ := data i (ib.trans mn)
  obtain ⟨eg,ed⟩ := inc i j lt (jb.trans mn) same
  obtain ⟨h,hH,z⟩ := f _ ub
  have cap : e j-e i≤ U*M := (Nat.sub_le_iff_le_add'.mpr ed).trans (Nat.mul_le_mul_left _ jb)
  obtain ⟨k,kh,no⟩ := z co _ (Nat.sub_pos_of_lt eg) cap (e i)
  have small : i+(j-i)*k≤ N := Nat.add_le_add ib
    (Nat.mul_le_mul ((Nat.sub_le _ _).trans jb) (kh.trans hH))
  obtain ⟨a,b⟩ := det.run lt same r eg k small
  have v := (data _ small).2.2
  rw [a,b] at v
  exact no v

#print axioms no_words

end
end SigmaFrequentBase

/-! A finite string of successive high powers, with bounded simple paths between them. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p B L U Q d N M R H : ℕ} {u e z : ℕ → ℕ}

structure Segment (p B L U N : ℕ) (u e z : ℕ → ℕ) : Prop where
  pr : p.Prime
  pos : ∀ i≤ N, 0< u i
  bound : ∀ i≤ N, u i≤ B
  cop : ∀ i≤ N, (u i).Coprime p
  inc : ∀ i j : ℕ, i< j → j≤ N → u i*p^e i < u j*p^e j
  step : ∀ i≤ N, z i+1=σ 1 (u i*p^e i)
  succ : ∀ i≤ N, Simple p B (z i)
  exp : ∀ i≤ N, e i≤ z i
  path : ∀ i< N, Path p B L (z i) (u (i+1)*p^e (i+1))
  rate : ∀ i< N, u (i+1)*p^e (i+1) ≤ U*p^e i

lemma Segment.advance (s : Segment p B L U N u e z) (i : ℕ) (hi : i< N) :
    e (i+1)≤ e i + U := by
  have ub : p^e (i+1)≤ p^(e i+U) := by
    apply (Nat.le_mul_of_pos_left _ (s.pos _ hi)).trans
    apply (s.rate i hi).trans
    rw [add_comm,pow_add]
    exact Nat.mul_le_mul_right _
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left s.pr.two_le _))
  by_contra! bad
  exact ub.not_gt (Nat.pow_lt_pow_right s.pr.one_lt bad)

lemma Segment.compare (s : Segment p B L U N u e z)
    (i j : ℕ) (lt : i< j) (jb : j≤ N) (same : u i=u j) :
    e i< e j ∧ e j≤ e i + U*j := by
  constructor
  · have w := s.inc i j lt jb
    rw [same] at w
    by_contra! bad
    exact w.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right s.pr.pos bad))
  have h := lt.le
  clear lt same
  induction j,h using Nat.le_induction with
  | base => exact Nat.le_add_right _ _
  | succ j _ ih =>
    rw [Nat.mul_succ,← add_assoc]
    exact (s.advance j jb).trans (Nat.add_le_add_right (ih (by omega)) _)

lemma Segment.force (s : Segment p B L U N u e z) (cap : p^B*U< Q) (co : Q.Coprime p)
    (period : ∀ i j : ℕ, i≤ N → j≤ N → e i ≡ e j [MOD d] →
      p^e i ≡ p^e j [MOD (p-1)*scale p B L Q]) : Horizon u e d N := by
  intro i j hi hj h m
  have w := period i j hi.le hj.le m
  have pwr : p^e i ≡ p^e j [MOD Q] :=
    w.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left ..) _)
  have g := sigma_agree s.pr (s.cop i hi.le) w
  rw [← s.step i hi.le,h,← s.step j hj.le] at g
  have a := (s.path i hi).sync s.pr (s.path j hj) (Q:=Q) (Nat.ModEq.add_right_cancel
    (Nat.ModEq.refl 1) g)
  have packet (t : ℕ) (ht : t< N) :
      ∃ r : ℕ, r≤ p^B*U ∧ p^B*(u (t+1)*p^e (t+1))=r*p^e t := by
    apply scaled s.pr (s.bound _ ht) _ (s.rate t ht)
    exact (Nat.le_mul_of_pos_left _ (s.pos t ht.le)).trans (s.inc t _ (Nat.lt_succ_self t) ht).le
  have eq := compare_scaled s.pr co cap a pwr (packet i hi) (packet j hj)
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add] at eq
  exact peel s.pr (s.cop _ hi) (s.cop _ hj) eq

#print axioms Segment.force
#print axioms Segment.compare

end
end SigmaFrequentBase

/-! Exclude finite strings longer than a bound depending only on their prime base, cofactor bound and gap bound. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {p B L U Q d N M R H : ℕ} {u e z : ℕ → ℕ}

theorem ceiling (p B L U : ℕ) (pr : p.Prime) :
    ∃ N H : ℕ, ∀ u e z : ℕ → ℕ, Segment p B L U H u e z → (∀ i≤ H, N≤ e i) → False := by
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
  obtain ⟨H,bad⟩ := no_words pr B U d dp
  refine ⟨N,H,?_⟩
  intro u e z s big
  apply bad u e (s.force cap co (fun i j hi hj => rep _ _ (big i hi) (big j hj))) _ s.compare
  intro i hi
  refine ⟨s.bound i hi,s.cop i hi,?_⟩
  obtain ⟨a,r,ap,ab,rp,rb,rh,ez⟩ := s.succ i hi
  exact ⟨a,r,ap,ab,rp,rb,rh,ez ▸ s.exp i hi,ez ▸ s.step i hi⟩

#print axioms ceiling

end
end SigmaFrequentBase

/-! Local growth and divisibility estimates assuming bounded representations on just one finite interval. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

variable {D H K M V : ℕ}

structure Patch (B a b : ℕ) (x c p e : ℕ → ℕ) : Prop where
  inc : StrictMono x
  edge : ∀ i, x (i+1)+1=σ 1 (x i)
  fact : ∀ i, a≤ i → i≤ b → x i=c i*p i^e i
  pos : ∀ i, 0< c i
  bound : ∀ i, c i≤ B
  pr : ∀ i, (p i).Prime
  co : ∀ i, (c i).Coprime (p i)
  exp : ∀ i, 0< e i

theorem Patch.rate (s : Patch B a b x c p e) (i : ℕ) (ai : a≤ i) (ib : i≤ b) : x (i+1) ≤ 2*B*x i := by
  calc
    _ ≤ x (i+1)+1 := Nat.le_succ _
    _ = σ 1 (c i)*σ 1 (p i^e i) := by
      rw [s.edge,s.fact i ai ib,isMultiplicative_sigma.map_mul_of_coprime ((s.co i).pow_right _)]
    _ ≤ (B*c i)*(2*p i^e i) := Nat.mul_le_mul
      ((sigma_sq_bound _).trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ (s.bound i)))
      (geometric_le (s.pr i) _)
    _ = _ := by rw [s.fact i ai ib]; ring

lemma Patch.window (s : Patch B a b x c p e) (ai : a≤ i) (ij : i≤ j) (jb : j≤ b) (hj : j≤ i+L) :
    x j ≤ ((2*B)^L*B)*p i^e i := by
  have u (l : ℕ) (hl : i+l≤ b) : x (i+l)≤(2*B)^l*x i := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',mul_assoc]
      exact (s.rate (i+l) (by omega) (by omega)).trans (Nat.mul_le_mul_left _ (ih (by omega)))
  have k := u (j-i) (by omega)
  rw [Nat.add_sub_of_le ij] at k
  apply k.trans
  have bp := (s.pos i).trans_le (s.bound i)
  apply (Nat.mul_le_mul_right (x i) (Nat.pow_le_pow_right (by positivity : 0<2*B)
    (by omega : j-i≤ L))).trans
  rw [s.fact i ai (ij.trans jb),mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (s.bound _))

theorem Patch.separate (s : Patch B a b x c p e) (ai : a≤ i) (ib : i≤ b) (h : p i=q)
    (big : B^2+q≤ e i) (next_dvd : q^(B^2+q) ∣ x (i+1)) : False := by
  have pr : q.Prime := h ▸ s.pr i
  have y : (q-1)+σ 1 (c i)+x (i+1)*(q-1)=σ 1 (c i)*q^(e i+1) := by
    have f := s.edge i
    rw [s.fact i ai ib,isMultiplicative_sigma.map_mul_of_coprime ((s.co i).pow_right _),h] at f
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


lemma Patch.large (s : Patch B a b x c p e) (ai : a≤ i) (ib : i≤ b)
    (high : B*(B+q+q^N)< i) : B+q+q^N< p i^e i := by
  by_contra! small
  have y := Nat.mul_le_mul (s.bound i) small
  rw [← s.fact i ai ib] at y
  exact high.not_ge ((s.inc.id_le i).trans y)

lemma Patch.simple_gt (s : Patch B a b x c p e) (ai : a≤ i) (ib : i≤ b)
    (high : B*(B+q+q^N)< i) (one : e i=1) : Simple q B (x i) := by
  have big := s.large ai ib high
  rw [one,pow_one] at big
  exact ⟨_,_,s.pos i,s.bound i,s.pr i,by omega,by omega,by rw [s.fact i ai ib,one,pow_one]⟩

lemma Patch.power_gt (s : Patch B a b x c p e) (ai : a≤ i) (ib : i≤ b)
    (high : B*(B+q+q^N)< i) (eq : p i=q) : N≤ e i := by
  have big := s.large ai ib high
  rw [eq] at big
  by_contra! small
  have pr : q.Prime := eq ▸ s.pr i
  have := Nat.pow_le_pow_right pr.pos small.le
  omega

#print axioms Patch.window
#print axioms Patch.separate

end
end SigmaFrequentBase

/-! A bounded list of consecutive marked positions in any finite interval with no long simple block. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

variable {D H K M V : ℕ}

lemma Dense.early (h : Dense e a L) : ∃ t, a< t 0 ∧ t 0≤ a+L ∧ Listing e t a L := by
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
  have z : a< t 0 ∧ t 0≤ a+L := by
    simpa only [t,zero_add,Function.iterate_one,max_self] using
      (show max a a< g a ∧ g a≤ max a a+L from ⟨(spec a).1,(spec a).2.1⟩)
  refine ⟨t,z.1,z.2,fun i => (u i).1,strictMono_nat_of_lt_succ (fun i => ?_),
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


structure Schedule (e t : ℕ → ℕ) (a b L H : ℕ) : Prop where
  lo : ∀ i, a≤ t i
  hi : ∀ i≤ H, t i< b
  inc : StrictMono t
  high : ∀ i≤ H, 2≤ e (t i)
  gap : ∀ i, t (i+1)≤ t i+L
  mid : ∀ i< H, ∀ j, t i< j → j< t (i+1) → e j<2

lemma schedule (lp : 0< L) (len : a+L*(H+1)< b)
    (marks : ∀ i≥ a, i+L< b → ∃ j> i, j≤ i+L ∧ 2≤ e j) :
    ∃ t, Schedule e t a b L H := by
  let f (i : ℕ) := if i< b then e i else 2
  have d : Dense f a L := by
    intro i ai
    by_cases h : i+L< b
    · obtain ⟨j,ij,ub,v⟩ := marks i ai h
      exact ⟨j,ij,ub,by rw [show f j=e j from ite_eq_left (ub.trans_lt h)]; exact v⟩
    exact ⟨i+L,by omega,le_rfl,by rw [show f (i+L)=2 from ite_eq_right h]⟩
  obtain ⟨t,_,up,w⟩ := d.early
  have ub (i : ℕ) : t i≤ a+L*(i+1) := by
    induction i with
    | zero => simpa using up
    | succ i ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact (w.gap i).trans (Nat.add_le_add_right ih _)
  have small (i : ℕ) (hi : i≤ H) : t i< b :=
    (ub i).trans_lt ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)) _).trans_lt len)
  refine ⟨t,w.lo,small,w.inc,?_,w.gap,?_⟩
  · intro i hi
    simpa only [f,ite_eq_left (small i hi)] using w.high i
  intro i hi j lo lt
  simpa only [f,ite_eq_left (lt.trans (small _ hi))] using w.mid i j lo lt

lemma Schedule.one (s : Patch B a b x c p e) (w : Schedule e t a b L H)
    (hi : i< H) (lo : t i< j) (up : j< t (i+1)) : e j=1 := by
  have := w.mid i hi j lo up
  have := s.exp j
  omega

#print axioms schedule

end
end SigmaFrequentBase

/-! Bound the number of consecutive high powers of a fixed base inside a patch, allowing arbitrary behavior outside. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

variable {D H K M V : ℕ}

lemma Patch.segment (s : Patch B a b x c p e) (w : Schedule e t a b L H)
    (pr : q.Prime) (mh : M< H) (fixed : ∀ i≤ M+1, p (t i)=q)
    (sz : B^2+q+B≤ N) (large : B*(B+q+q^N)< a) :
    Segment q B L ((2*B)^L*B) M (fun i => c (t i)) (fun i => e (t i)) (fun i => x (t i+1)) ∧
    ∀ i≤ M, N≤ e (t i) := by
  have ub (i : ℕ) (hi : i≤ M+1) : t i≤ b := (w.hi _ (hi.trans mh)).le
  have big (i : ℕ) (hi : i≤ M+1) : N≤ e (t i) :=
    s.power_gt (w.lo i) (ub i hi) (large.trans_le (w.lo i)) (fixed i hi)
  have form (i : ℕ) (hi : i≤ M+1) : x (t i)=c (t i)*q^e (t i) := by
    rw [s.fact _ (w.lo i) (ub i hi),fixed i hi]
  have dv (i r : ℕ) (hi : i≤ M+1) (hr : r≤ N) : q^r ∣ x (t i) := by
    rw [form i hi]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (hr.trans (big i hi))) _
  have between (i : ℕ) (hi : i≤ M) (j : ℕ) (lo : t i< j) (up : j< t (i+1)) :
      Simple q B (x j) := by
    have v := (w.lo i).trans lo.le
    exact s.simple_gt v (up.le.trans (ub _ (by omega))) (large.trans_le v)
      (w.one s (hi.trans_lt mh) lo up)
  have low (i : ℕ) (hi : i≤ M) : Simple q B (x (t i+1)) := by
    have h : t i+1< t (i+1) := by
      apply lt_of_le_of_ne (w.inc (Nat.lt_succ_self i) : t i+1≤ t (i+1))
      intro eq
      apply s.separate (w.lo i) (ub _ (by omega)) (fixed i (by omega))
        ((show B^2+q≤ N by omega).trans (big _ (by omega)))
      rw [eq]
      exact dv _ _ (by omega) (by omega)
    exact between i hi _ (Nat.lt_succ_self _) h
  refine ⟨⟨pr,fun i _ => s.pos _,fun i _ => s.bound _,?_,?_,?_,low,?_,?_,?_⟩,
    fun i hi => big _ (by omega)⟩
  · intro i hi
    rw [← fixed i (by omega)]
    exact s.co _
  · intro i j ij hj
    have r := s.inc (w.inc ij)
    rw [form i (by omega),form j (by omega)] at r
    exact r
  · intro i hi
    rw [s.edge,form i (by omega)]
  · intro i hi
    apply (show e (t i)≤ x (t i) from ?_).trans (s.inc (Nat.lt_succ_self (t i))).le
    rw [form i (by omega)]
    exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left pr.two_le _).trans
      (Nat.le_mul_of_pos_left _ (s.pos _)))
  · intro i hi
    have run := Path.from_rows s.edge
      (w.inc (Nat.lt_succ_self i) : t i+1≤ t (i+1)) (dv (i+1) B (by omega) (by omega))
      (between i hi.le)
    rw [form (i+1) (by omega)] at run
    have := w.gap i
    exact run.weaken (by omega)
  · intro i hi
    have rate := s.window (w.lo i) (w.inc (Nat.lt_succ_self i)).le
      (ub (i+1) (by omega)) (w.gap i)
    rw [fixed i (by omega),form (i+1) (by omega)] at rate
    exact rate

#print axioms Patch.segment

end
end SigmaFrequentBase

/-! A uniform obstruction to a long fixed-base string with a bounded prime base in a local patch. -/

namespace SigmaFrequentBase
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

variable {D H K M V : ℕ}

def NoPrefix (B L q J : ℕ) : Prop :=
  ∀ (x c p e t : ℕ → ℕ) (a b H : ℕ), Patch B a b x c p e →
    Schedule e t a b L H → J< a → J≤ H → (∀ i≤ J, p (t i)=q) → False

theorem local_bound (B L q : ℕ) : ∃ J, NoPrefix B L q J := by
  by_cases pr : q.Prime
  · obtain ⟨N,M,g⟩ := ceiling q B L ((2*B)^L*B) pr
    let R := B^2+q+B+N
    let J := B*(B+q+q^R)+(M+1)
    refine ⟨J,?_⟩
    intro x c p e t a b H s w late len fixed
    have ml : M+1≤ J := Nat.le_add_left _ _
    have bg : B*(B+q+q^R)< a := (Nat.le_add_right _ (M+1)).trans_lt late
    obtain ⟨v,big⟩ := s.segment w pr (show M< H from ml.trans len)
      (fun i hi => fixed i (hi.trans ml)) (show B^2+q+B≤ R from Nat.le_add_right _ _) bg
    exact g _ _ _ v (fun i hi => (show N≤ R from Nat.le_add_left _ _).trans (big i hi))
  refine ⟨0,?_⟩
  intro x c p e t a b H s _ _ _ fixed
  exact pr ((fixed 0 le_rfl) ▸ s.pr (t 0))

theorem all_prefixes (B L V : ℕ) : ∃ J : ℕ, ∀ q≤ V, NoPrefix B L q J := by
  obtain ⟨J,h⟩ := cap_witness V (P:=NoPrefix B L) (fun q _ => local_bound B L q)
  refine ⟨J,?_⟩
  intro q hq x c p e t a b H s w late len fixed
  obtain ⟨j,jJ,k⟩ := h q hq
  exact k _ _ _ _ _ _ _ _ s w (jJ.trans_lt late) (jJ.trans len)
    (fun i hi => fixed _ (hi.trans jJ))

#print axioms all_prefixes

end
end SigmaFrequentBase

/-! Geometric intervals and pure prime powers under only local assumptions. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

variable {D H K M V : ℕ}

lemma Patch.pure (s : Patch B a b x c p e) (ai : a≤ i) (ib : i< b) (h : c i=1) :
    x (i+1)=p i*σ 1 (p i^(e i-1)) := by
  have he : e i-1+1=e i := Nat.sub_add_cancel (s.exp i)
  have y := pure_formula (s.pr i) (e i-1)
  rw [he] at y
  have z := s.edge i
  rw [s.fact i ai ib.le,h,one_mul,y] at z
  exact Nat.add_right_cancel z

lemma Patch.low_gt (s : Patch B a b x c p e) (ai : a≤ i) (ib : i< b) (h : e i=1) : 1< c i := by
  by_contra! bad
  have z := s.pos i
  have t := s.pure ai ib (by omega : c i=1)
  have inc := s.inc (Nat.lt_succ_self i)
  rw [h] at t
  have eq := s.fact i ai ib.le
  rw [h,show c i=1 by omega] at eq
  simp at t eq
  exact inc.ne (eq.trans t.symm)

lemma Patch.pure_base (s : Patch B a b x c p e) (ai : a≤ i) (ib : i< b) (h : c i=1) : p i≤ B := by
  by_contra! big
  have q := s.pr i
  have co := q.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (s.pos (i+1)) ((s.bound _).trans_lt big))
  have w := s.pure ai ib h
  rw [s.fact (i+1) (by omega) ib] at w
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
  have ne : e i≠1 := fun v => (s.low_gt ai ib v).ne h.symm
  have high : 2≤ e i := by have := s.exp i; omega
  have le := s.inc (Nat.lt_succ_self i)
  rw [s.fact i ai ib.le,s.fact (i+1) (by omega) ib,← ep,h,one_mul,show e (i+1)=1 by have := s.exp (i+1); omega,
    pow_one] at le
  have k := Nat.pow_le_pow_right q.pos high
  rw [pow_two] at k
  exact le.not_ge ((Nat.mul_le_mul_right _ ((s.bound _).trans big.le)).trans k)

lemma Patch.start (s : Patch B a b x c p e) (ai : a≤ i) (ib : i< b) :
    ∃ M P Q Z, Arc (σ 1 (p i^degree (c i) (e i))) (x (i+1)) (3*B) M P Q Z := by
  by_cases h : c i=1
  · have v := s.pure ai ib h
    have b := s.pure_base ai ib h
    have pb := (s.pr i).two_le
    refine ⟨3,3*p i,1,1,by decide,by decide,by omega,by omega,?_,by omega,?_⟩
    · exact Nat.le_trans (by omega : 3*p i≤3*B) (Nat.le_self_pow (by decide) _)
    rw [v]
    simp only [degree,h,↓reduceIte]
    ring
  have gt : 1< c i := by have := s.pos i; omega
  have u := begin_at gt (s.co i) ((s.fact i ai ib.le) ▸ s.edge i :
    x (i+1)+1=σ 1 (c i*p i^e i))
  simp only [degree,h,↓reduceIte]
  exact ⟨_,_,_,_,grow_arc u ((s.bound i).trans (by omega))⟩

lemma Patch.simple (s : Patch B a b x c p e) (ai : a≤ i) (ib : i< b) (h : e i=1) : SimpleRow (x i) (c i) :=
  ⟨s.low_gt ai ib h,p i,s.pr i,s.co i,by rw [s.fact i ai ib.le,h,pow_one]⟩

lemma Patch.walk (s : Patch B a b x c p e) (ai : a≤ i) (jb : j< b) (ij : i< j) (mid : ∀ l, i< l → l< j → e l=1) :
    ∃ M P Q Z, Arc (σ 1 (p i^degree (c i) (e i))) (x j) ((3*B)^(j-i)) M P Q Z := by
  induction j,ij using Nat.le_induction with
  | base =>
    rw [show i.succ-i=1 by omega,pow_one]
    exact s.start ai (Nat.lt_trans (Nat.lt_succ_self _) jb)
  | succ n hn ih =>
    obtain ⟨M,P,Q,Z,h⟩ := ih (by omega) (fun l il ln => mid l il (by omega))
    obtain ⟨hc,r,pr,co,eq⟩ := s.simple (by omega) (by omega) (mid n hn (Nat.lt_succ_self _))
    have u := h.next hc pr co eq (s.edge n)
    rw [show n+1-i=n-i+1 by omega,pow_succ]
    exact ⟨_,_,_,_,grow_arc u (Nat.mul_le_mul_left _ ((s.bound _).trans (by omega)))⟩

lemma Patch.late_pure (s : Patch B a b x c p e) (ai : a≤ i) (ib : i< b) (hi : B^3< i) (z : c i=1) : 4≤ e i := by
  by_contra! bad
  have v : i≤ x i := s.inc.id_le i
  rw [s.fact i ai ib.le,z,one_mul] at v
  exact hi.not_ge (v.trans ((Nat.pow_le_pow_right (s.pr i).pos
    (by omega : e i≤3)).trans (Nat.pow_le_pow_left (s.pure_base ai ib z) 3)))

lemma Patch.head_le (s : Patch B a b x c p e) (ai : a≤ i) (ib : i< b) :
    x i ≤ B*p i^degree (c i) (e i) := by
  rw [s.fact i ai ib.le,degree]
  by_cases z : c i=1
  · have h := s.exp i
    simp only [z,↓reduceIte,one_mul]
    have v : p i^e i=p i*p i^(e i-1) := by rw [← pow_succ',Nat.sub_add_cancel h]
    exact v.trans_le (Nat.mul_le_mul_right _ (s.pure_base ai ib z))
  simp only [z,↓reduceIte]
  exact Nat.mul_le_mul_right _ (s.bound i)

#print axioms Patch.walk
#print axioms Patch.late_pure
#print axioms Patch.head_le
end
end SigmaFrequentBase

/-! A close pair with total exponent at least five forces equality and a bound on the common prime. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

variable {D H K M V : ℕ}

lemma prime_ceiling {p m w P d : ℕ} (pr : p.Prime) (pos : 0< P)
    (he : P*p^(d+1)=(p-1)*m*w) : p≤ P+1 := by
  have co : p.Coprime (p-1) := (Nat.coprime_self_sub_right pr.pos).mpr (Nat.coprime_one_right _)
  have dv : p-1 ∣ P*p^(d+1) := by rw [he,mul_assoc]; exact dvd_mul_right ..
  have le := Nat.le_of_dvd pos ((co.symm.pow_right (d+1)).dvd_of_dvd_mul_right dv)
  omega

theorem patch_cross (B L : ℕ) :
    ∃ N : ℕ, ∀ (x c p e : ℕ → ℕ) (a b : ℕ), Patch B a b x c p e →
    ∀ i j : ℕ, a≤ i → j< b → N< i → i< j → j≤ i+L → 2≤ e i → 2≤ e j → 5≤ e i+e j →
      (∀ l, i< l → l< j → e l=1) → p i=p j ∧ p i≤ ((3*B)^L)^2+1 := by
  obtain ⟨C,_,h⟩ := all_exponents
  let W := (3*B)^L*B
  refine ⟨B^3+B*(2*W)^C,?_⟩
  intro x c p e a b s i j ai jb hi ij ijL ei ej sum mid
  by_contra n
  let d := degree (c i) (e i)
  have u : 2≤ d ∧ (3≤ d ∨ 3≤ e j) := by
    by_cases z : c i=1
    · have k := s.late_pure ai (by omega) (by omega : B^3< i) z
      simp only [d,degree,z,↓reduceIte]
      omega
    simp only [d,degree,z,↓reduceIte]
    omega
  obtain ⟨M,P,Q,Z,r⟩ := s.walk ai jb ij mid
  let A := (3*B)^(j-i)
  have bp := (s.pos i).trans_le (s.bound i)
  have le : A*c j≤ W := Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity)
    (by omega : j-i≤ L)) (s.bound j)
  have cj := s.pos j
  have qp := (s.pr j).pos
  have low := arc_pair r qp (s.fact j (by omega) jb.le) ej u.2
  have z := h d (p i) _ A _ _ _ _ (A*c j) (p j^(e j-1)) (c j*p j) u.1 (s.pr i) r
    (Nat.le_mul_of_pos_right _ cj) (Nat.mul_pos cj qp) (pow_pos qp _) (by
      rw [s.fact j (by omega) jb.le,mul_assoc,← pow_succ',Nat.sub_add_cancel (s.exp j)])
    ⟨e j-1,pow_dvd_pow_of_dvd (dvd_mul_left _ _) _⟩ low
  have sm := z (by
    intro he
    by_cases ne : p i=p j
    · have pp := r.qp
      have lo := r.lo
      have gt : 0< P := by omega
      have leA : A≤ (3*B)^L := Nat.pow_le_pow_right (by positivity) (by omega : j-i≤ L)
      have lt := r.pb.trans (Nat.pow_le_pow_left leA 2)
      exact (n ⟨ne,(prime_ceiling (s.pr i) gt he).trans (Nat.succ_le_succ lt)⟩).elim
    rw [s.fact j (by omega) jb.le] at he
    exact (Shift.cancel (s.pr i) (s.pr j) ne he r.mp cj).trans (Nat.mul_le_mul_right _ r.mb))
  have b := sm.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) C)
  have upper := ((show i≤ x i from s.inc.id_le i).trans (s.head_le ai (by omega))).trans
    (Nat.mul_le_mul_left _ b)
  omega

#print axioms patch_cross
end
end SigmaFrequentBase

/-! Handle three squares and same-prime jumps starting with a square, using local bounds. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

variable {D H K M V : ℕ}

lemma Patch.sq (s : Patch B a b x c p e) (ai : a≤ i) (ib : i< b) (hi : B^3< i) (u : e i=2) :
    SquareRow (x i) (c i) (p i) := by
  have t := s.pos i
  have v := s.late_pure ai ib hi
  refine ⟨by omega,s.pr i,s.co i,?_⟩
  rw [s.fact i ai ib.le,u]

lemma patch_three (B L : ℕ) :
    ∃ N : ℕ, ∀ (x c p e : ℕ → ℕ) (a b : ℕ), Patch B a b x c p e →
      ∀ i j k : ℕ, a≤ i → k< b → N< i → i< j → j< k → k≤ i+2*L → e i=2 → e j=2 → e k=2 →
      (∀ l, i< l → l< k → l≠j → e l=1) → False := by
  obtain ⟨C,_,t⟩ := SigmaVojta.triple
  refine ⟨B^3+(2*B^(2*L+1))^C,?_⟩
  intro x c p e a b s i j k ai kb hi ij jk kl u v w g
  have h := t x c s.edge i j k (p i) (p j) (p k) ij jk
    (s.sq (by omega) (by omega) (by omega) u) (s.sq (by omega) (by omega) (by omega) v) (s.sq (by omega) (by omega) (by omega) w)
    (fun l il lk ne => s.simple (by omega) (by omega) (g l il lk ne))
  have bp := (s.pos i).trans_le (s.bound i)
  have le : (∏ l ∈ Ico i (k+1),c l)≤ B^(2*L+1) := by
    calc
      _ ≤ ∏ _l ∈ Ico i (k+1),B := by gcongr with l; exact s.bound l
      _ = B^(k+1-i) := by rw [prod_const,Nat.card_Ico]
      _ ≤ _ := Nat.pow_le_pow_right bp (by omega)
  have u' := (show j≤ x j from s.inc.id_le j).trans (h.trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) C))
  omega

lemma Patch.square_jump (s : Patch B a b x c p e) (ai : a≤ i) (ij : i< j) (jb : j< b)
    (hj : j≤ i+L) (u : e i=2) (v : 3≤ e j)
    (eq : p i=p j) : i≤ B*((2*B)^L*B)^2 := by
  have hp := (s.pr i).pos
  have l := s.window ai ij.le jb.le hj
  rw [u] at l
  have a : p i*(p i)^2≤ x j := by
    rw [s.fact j (by omega) jb.le,eq,← pow_succ']
    exact (Nat.pow_le_pow_right (s.pr j).pos v).trans (Nat.le_mul_of_pos_left _ (s.pos j))
  have h := Nat.le_of_mul_le_mul_right (a.trans l) (pow_pos hp _)
  have w : i≤ x i := s.inc.id_le i
  rw [s.fact i ai (by omega),u] at w
  exact w.trans (Nat.mul_le_mul (s.bound _) (Nat.pow_le_pow_left h 2))

#print axioms patch_three
#print axioms Patch.square_jump
end
end SigmaFrequentBase

/-! Uniform simple intervals from an arbitrary finite patch of bounded cofactors. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

variable {D H K M V : ℕ}

theorem short_clumps (B L : ℕ) :
    ∃ N H : ℕ, ∀ (x c p e t : ℕ → ℕ) (a b : ℕ), Patch B a b x c p e →
      N< a → Schedule e t a b L H → False := by
  obtain ⟨N,cross⟩ := patch_cross B L
  obtain ⟨M,three⟩ := patch_three B L
  obtain ⟨J,no⟩ := all_prefixes B L (((3*B)^L)^2+1)
  refine ⟨J+N+M+B*((2*B)^L*B)^2,J+2,?_⟩
  intro x c p e t a b s late w
  have step (i : ℕ) (hi : i≤ J) :
      p (t i)=p (t (i+1)) ∧ p (t i)≤ ((3*B)^L)^2+1 := by
    have lo := w.lo i
    have lj := w.lo (i+1)
    have up := w.hi (i+1) (by omega)
    have uk := w.hi (i+1+1) (by omega)
    have ij : t i< t (i+1) := w.inc (Nat.lt_succ_self i)
    have jk : t (i+1)< t (i+1+1) := w.inc (Nat.lt_succ_self (i+1))
    have ei := w.high i (by omega)
    have ej := w.high (i+1) (by omega)
    have ek := w.high (i+1+1) (by omega)
    have g := w.gap i
    have h := w.gap (i+1)
    by_cases sum : 5≤ e (t i)+e (t (i+1))
    · exact cross _ _ _ _ _ _ s _ _ lo up (by omega) ij g ei ej sum
        (fun _ il lj => w.one s (by omega) il lj)
    have a2 : e (t i)=2 := by omega
    have b2 : e (t (i+1))=2 := by omega
    exfalso
    by_cases c2 : e (t (i+1+1))=2
    · apply three _ _ _ _ _ _ s _ _ _ lo uk (by omega) ij jk (by omega) a2 b2 c2
      intro l il lk ne
      rcases lt_or_gt_of_ne ne with lt|lt
      · exact w.one s (by omega) il lt
      exact w.one s (by omega) lt lk
    have eq := cross _ _ _ _ _ _ s _ _ lj uk (by omega) jk h ej ek (by omega)
      (fun _ il lk => w.one s (by omega) il lk)
    have small := s.square_jump lj jk uk h b2 (by omega) eq.1
    omega
  have eq (i : ℕ) (hi : i≤ J) : p (t i)=p (t 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (step i (by omega)).1.symm.trans (ih (by omega))
  exact no _ (step 0 (by omega)).2 _ _ _ _ _ _ _ _ s w (by omega) (by omega) eq

theorem uniform (B L : ℕ) (lp : 0< L) :
    ∃ N K : ℕ, ∀ (x c p e : ℕ → ℕ) (a b : ℕ), Patch B a b x c p e →
    N< a → a+K≤ b → ∃ i≥ a, i+L≤ b ∧ ∀ j< L, e (i+j)=1 := by
  obtain ⟨N,H,stop⟩ := short_clumps B L
  refine ⟨N,L*(H+1)+1,?_⟩
  intro x c p e a b s late len
  by_contra! bad
  have d (i : ℕ) (hi : a≤ i) (ib : i+L< b) : ∃ j> i, j≤ i+L ∧ 2≤ e j := by
    obtain ⟨j,jl,h⟩ := bad (i+1) (by omega) (by omega)
    have := s.exp (i+1+j)
    exact ⟨i+1+j,by omega,by omega,by omega⟩
  obtain ⟨t,w⟩ := schedule lp (by omega : a+L*(H+1)< b) d
  exact stop _ _ _ _ _ _ _ s late w

#print axioms short_clumps
#print axioms uniform
end
end SigmaFrequentBase

/-! Every sufficiently late represented block of one fixed length contains a prescribed run of simple terms. -/

namespace SigmaFrequentBase
noncomputable section
open Finset ArithmeticFunction SigmaVojta SigmaVojta.Shift
open scoped ArithmeticFunction.sigma

variable {x c p e : ℕ → ℕ} {B q N a b i j l L : ℕ}
variable {t : ℕ → ℕ}

variable {D H K M V : ℕ}

lemma make_patch (inc : StrictMono x) (edge : ∀ i, x (i+1)+1=σ 1 (x i))
    (ab : a≤ b) (h : ∀ i≥ a, i≤ b → Represented B (x i)) :
    ∃ c p e, Patch B a b x c p e := by
  let f (i : ℕ) := min b (max a i)
  have lo (i : ℕ) : a≤ f i := le_min ab (le_max_left ..)
  have hi (i : ℕ) : f i≤ b := min_le_left ..
  choose c p e data using fun i => h (f i) (lo i) (hi i)
  refine ⟨c,p,e,inc,edge,?_,fun i => (data i).1,fun i => (data i).2.1,
    fun i => (data i).2.2.1,fun i => (data i).2.2.2.1,fun i => (data i).2.2.2.2.1⟩
  intro i ai ib
  simpa only [f,max_eq_right ai,min_eq_right ib] using (data i).2.2.2.2.2

lemma Patch.run (s : Patch B a b x c p e) (ai : a≤ i) (ib : i< b) (one : e i=1)
    (big : B*V< i) : Run B V (x i) := by
  have f := s.fact i ai ib.le
  rw [one,pow_one] at f
  refine ⟨_,_,s.low_gt ai ib one,s.bound _,s.pr _,?_,s.co _,f⟩
  by_contra! bad
  have u := Nat.mul_le_mul (s.bound i) bad
  rw [← f] at u
  exact big.not_ge ((s.inc.id_le i).trans u)

theorem finite_orbit (B L : ℕ) :
    ∃ K : ℕ, 0< K ∧ ∀ n : ℕ, 1< n →
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, (x i).Prime) ∨
    (∀ R a : ℕ, B*R≤ a → (∀ i≥ a, i< a+K → Represented B (x i)) →
      ∃ i≥ a, i+L≤ a+K ∧ ∀ j< L, Run B R (x (i+j))) := by
  obtain ⟨N,K,z⟩ := uniform B (L+1) (Nat.succ_pos _)
  refine ⟨N+1+K+1,by omega,?_⟩
  intro n hn x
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
  intro R a large h
  obtain ⟨c,p,e,s⟩ := make_patch (a:=a+(N+1)) (b:=a+(N+1)+K) inc edge
    (by omega) (fun i hi ib => h i (by omega) (by omega))
  obtain ⟨i,lo,up,v⟩ := z _ _ _ _ _ _ s (by omega) le_rfl
  refine ⟨i,by omega,by omega,?_⟩
  intro j hj
  exact s.run (by omega) (by omega) (v j (by omega)) (by omega)

#print axioms make_patch
#print axioms finite_orbit
end
end SigmaFrequentBase
