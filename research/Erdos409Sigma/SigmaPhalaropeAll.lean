import SigmaRedpollAll
import SigmaRazorbillAll

/-! A fourth-power lower bound at every prime row from small affine relations on its chain. -/

/- Quartic normalization of a prime chain with small affine relations. -/

/- The quartic path constructed from the prime chain has exactly its original samples. -/

namespace SigmaPhalarope
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaPetrel (Point)
open SigmaRazorbill (Related realize rows row)
open SigmaRedpoll (Fitted common_fit fromRow long)
variable {N K k n i j a q D E : ℕ}
variable {R x y L M : ℤ} {f : Fin 4 → ℤ}
variable {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

lemma sample (z : Point L 0) (e : z.F = rows Y T s x i) (l : i≤ k)
    (w : Track k R (fun i => Y i) (fun i => A i) T s) :
    z.site.q=Y i ∧ z.site.a=A i := by
  obtain ⟨h,t⟩ := z.site.record
  conv_lhs at h => rw [e]
  conv_lhs at t => rw [e]
  simp only [rows,row,eval_comp,SigmaRazorbill.evaluated,Nat.cast_zero,mul_zero,add_zero] at h t
  have r := w.point l
  simp only [Int.cast_natCast] at r
  exact ⟨by exact_mod_cast h.symm, by exact_mod_cast t.symm.trans r⟩

lemma lifted (h : k≤ n) (p : Quintic N n A Y) (hq : R^2048 ≤ N)
    (w : Track k R (fun i => Y i) (fun i => A i) T s) (d : (T 0).natDegree=2) :
    ∃ L : ℤ, ∃ X : ℕ → Point L 0, L≤ N ∧ SigmaPetrel.Path X k ∧
      ∀ i≤ k,(X i).site.q=Y i ∧ (X i).site.a=A i := by
  obtain ⟨x,f,b,t⟩ := w.chart 0 (Nat.zero_le _)
  choose X e using fun i => realize w b t h p hq d (min_le_right i k)
  refine ⟨_,X,(le_abs_self _).trans ((SigmaRazorbill.bound b).trans hq),?_,?_⟩
  · intro i l
    rw [e,e,min_eq_left l,min_eq_left l.le]
    exact SigmaRazorbill.step w x l
  intro i l
  apply sample (X i) _ l w (x:=x)
  rw [e,min_eq_left l]

#print axioms sample
#print axioms lifted
end
end SigmaPhalarope

/- Read small integer affine relations and two-sided cofactor bounds from the normalized contact. -/

namespace SigmaPhalarope
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaPetrel (Point)
open SigmaRazorbill (Related realize rows row)
open SigmaRedpoll (Fitted common_fit fromRow long)
variable {N K k n i j a q D E : ℕ}
variable {R x y L M : ℤ} {f : Fin 4 → ℤ}
variable {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

def Linked (E a q r : ℕ) :=
  Related E q r ∧ a ≤ E*q^2 ∧ q^2 ≤ E*a

lemma linked {r : ℕ} (p : 0< M)
    (w : Fitted M (q:ℤ) (r:ℤ) (a:ℤ)) : Linked (2*M.toNat) a q r := by
  have h : ((2*M.toNat:ℕ):ℤ)=2*M := by rw [Nat.cast_mul,Int.toNat_of_nonneg p.le];rfl
  refine ⟨?_,?_,?_⟩
  · obtain ⟨b,c,d,b₀,k,m,j,g,_⟩ := w.witness
    have u : c≠0 := left_ne_zero_of_mul k.ne'
    have v : d≠0 := right_ne_zero_of_mul k.ne'
    have l : d^2 ≤ M := Int.le_of_dvd p j
    have y : c^2 ≤ M := Int.le_of_dvd p (by rw [←m];exact dvd_mul_left ..)
    refine ⟨d,-(d*q-c*r),c,v,u,?_,?_,?_,by ring⟩
    · rw [h,abs_le]
      constructor <;> nlinarith [Int.le_self_sq d,Int.le_self_sq (-d)]
    · rwa [h,abs_neg]
    · rw [h,abs_le]
      constructor <;> nlinarith [Int.le_self_sq c,Int.le_self_sq (-c)]
  · have j := w.upper
    rw [←h] at j
    exact_mod_cast j
  have j := w.lower
  rw [←h] at j
  exact_mod_cast j

lemma reduced (h : k≤ n) (p : Quintic N n A Y) (hq : R^2048 ≤ N)
    (w : Track k R (fun i => Y i) (fun i => A i) T s) (d : (T 0).natDegree=2)
    (l : long m< k) :
    1000^(2^(m+3))≤N ∧ ∃ E : ℕ, E^(2^(m+3))≤ N ∧ ∀ j, fromRow m≤ j → j< k → Linked E (A j) (Y j) (Y (j+1)) := by
  obtain ⟨L,X,i,v,u⟩ := lifted h p hq w d
  cases k with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ n =>
    obtain ⟨G,M,_,a,_,b,f⟩ := common_fit (k:=m) v (Nat.le_of_lt_succ l)
    refine ⟨?_,2*M.toNat,?_,?_⟩
    · have y : (1000:ℤ)≤1000*M := by omega
      exact_mod_cast (pow_le_pow_left₀ (by decide) y (2^(m+3))).trans (b.trans i)
    · have c : ((2*M.toNat:ℕ):ℤ) ≤ 1000*M := by
        rw [Nat.cast_mul,Int.toNat_of_nonneg a.le]
        norm_num
        omega
      exact_mod_cast (pow_le_pow_left₀ (by positivity) c (2^(m+3))).trans (b.trans i)
    intro j x y
    have p₀ := f j x (Nat.le_of_lt_succ y)
    rw [(u j y.le).1,(u j y.le).2,(u (j+1) y).1] at p₀
    exact linked a p₀

#print axioms Linked
#print axioms linked
#print axioms reduced
end
end SigmaPhalarope

/- Far enough into a long affine chain the heights of the relations improve to any prescribed power of the level. -/

namespace SigmaPhalarope
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaPetrel (Point)
open SigmaRazorbill (Related realize rows row)
open SigmaRedpoll (Fitted common_fit fromRow long)
variable {N K k n i j a q D E : ℕ}
variable {R x y L M : ℤ} {f : Fin 4 → ℤ}
variable {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

theorem shrink (p : Quintic N K A Y) (g : 8≤ D) (b : D^2048 ≤ N)
    (c : ∀ i< K,Related D (Y i) (Y (i+1))) (a : ∃ i,i+2≤ K ∧ D^600*A i ≤ Y i^3)
    (l : long m+2< K) :
    1000^(2^(m+3))≤N ∧ ∃ E : ℕ, E^(2^(m+3))≤ N ∧
      ∀ j, fromRow m≤ j → j+2< K → Linked E (A j) (Y j) (Y (j+1)) := by
  obtain ⟨i,r,t⟩ := a
  have z : 5≤ long m :=
    le_trans (show 5≤ SigmaRedpoll.margin from le_max_left ..)
      (Nat.le_add_left ..)
  let k := K-2
  have e : K=k+2 := by omega
  have l' : i ≤ k := by omega
  have d : 2 ≤ k := by omega
  have h : k ≤ K := by omega
  have hq : (D:ℤ)^2048≤ N := by exact_mod_cast b
  let _ : Nonempty Change := ⟨⟨0,0,0⟩⟩
  choose! links v using fun i (y : i< K) => (c i y).get g
  have f := p.toPath (by exact_mod_cast g : 8 ≤ (D:ℤ)) hq v
  rw [e] at f
  obtain ⟨T,w⟩ := f.lift
  have u : (T 0).natDegree=2 :=
    le_antisymm (w.margin l' (by exact_mod_cast t)) (w.lower d)
  obtain ⟨r₀,E,b₀,w₀⟩ := reduced h p hq w u (m:=m) (by omega)
  exact ⟨r₀,E,b₀,fun j a y => w₀ j a (by omega)⟩

#print axioms shrink
end
end SigmaPhalarope

/- The state is increasing but costs at most a factor of six per edge. -/

namespace SigmaPhalarope
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaPetrel (Point)
open SigmaRazorbill (Related realize rows row)
open SigmaRedpoll (Fitted common_fit fromRow long)
variable {N K k n i j a q D E : ℕ}
variable {R x y L M : ℤ} {f : Fin 4 → ℤ}
variable {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

def state (A Y : ℕ → ℕ) (j : ℕ) := A j*(Y j)^2

lemma size {b r : ℕ} (p : 0< a) (t : 0< q)
    (h : b*r^2+1=(a+1)*(q^2+q+1)) :
    a*q^2 < b*r^2 ∧ b*r^2≤6*(a*q^2) := by
  have z : q^2+q+1 ≤ 3*q^2 := by nlinarith [Nat.le_self_pow (by decide : (2:ℕ)≠0) q]
  have l : a+1 ≤ 2*a := by omega
  constructor
  · nlinarith
  · nlinarith only [h,Nat.mul_le_mul l z]

lemma growth (p : Quintic N K A Y) (v : j≤ K) :
    state A Y 0 ≤ state A Y j ∧ state A Y j ≤ 6^j*state A Y 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ih (by omega)
    have t := p.1 j (by omega)
    have z := size t.1.pos t.2.1.pos (p.2 j v)
    refine ⟨h.1.trans z.1.le,?_⟩
    rw [pow_succ',mul_assoc]
    exact z.2.trans (Nat.mul_le_mul_left _ h.2)

set_option exponentiation.threshold 5000 in
lemma margin (p : Quintic N K A Y) (g : 8≤ D) (b : D^2048 ≤ N)
    (u : state A Y 0 ≤ N^4) : D^600*A 0 ≤ Y 0^3 := by
  have z := p.1 0 (Nat.zero_le _)
  obtain ⟨_,q,_,_,_,_,v,_⟩ := z
  have e : D^600≤ N := (Nat.pow_le_pow_right (show 0< D by omega) (by decide)).trans b
  apply le_of_mul_le_mul_right _ (pow_pos q.pos 2)
  rw [mul_assoc,←pow_add]
  have t := Nat.mul_le_mul e u
  rw [←pow_succ'] at t
  exact t.trans (Nat.pow_le_pow_left v.le _)

#print axioms state
#print axioms size
#print axioms growth
#print axioms margin
end
end SigmaPhalarope

/- Bound the propagated error by a single power of the level. -/

namespace SigmaPhalarope
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaPetrel (Point)
open SigmaRazorbill (Related realize rows row)
open SigmaRedpoll (Fitted common_fit fromRow long)
variable {N K k n i j a q D E : ℕ}
variable {R x y L M : ℤ} {f : Fin 4 → ℤ}
variable {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

lemma pack (h : E^(2^(m+3))≤ N) (u : D^(2^(m+1))≤ N) :
    (E*D)^(2^m)≤ N := by
  have v : E^(2^(m+1))≤ N := by
    rcases Nat.eq_zero_or_pos E with rfl|e
    · simp
    exact (Nat.pow_le_pow_right e (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
      (Nat.add_le_add_left (by decide : 1≤3) m))).trans h
  rw [pow_succ,pow_mul] at v u
  rw [mul_pow]
  nlinarith only [v,u,sq_nonneg ((E^(2^m):ℤ)-D^(2^m))]

lemma reaches (l : N< q) {r : ℕ} (k : Linked E a q r) :
    N^4< E*(a*q^2) := by
  have v := Nat.pow_lt_pow_left l (by decide : (4:ℕ)≠0)
  apply v.trans_le
  rw [show (4:ℕ)=2+2 by decide,pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ k.2.2

lemma pay (l : N^4< E*(D*a)) (h : E^(2^(m+3))≤ N) (u : D^(2^(m+1))≤ N) :
    N^(4*2^m)< N*a^(2^m) := by
  rw [pow_mul]
  rw [←mul_assoc] at l
  have e := Nat.pow_lt_pow_left l (show (2:ℕ)^m≠0 by positivity)
  rw [mul_pow] at e
  exact e.trans_le (Nat.mul_le_mul_right _ (pack h u))

#print axioms pack
#print axioms reaches
#print axioms pay
end
end SigmaPhalarope

/- The level bounds the relative change of the state along the short initial segment. -/

namespace SigmaPhalarope
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaPetrel (Point)
open SigmaRazorbill (Related realize rows row)
open SigmaRedpoll (Fitted common_fit fromRow long)
variable {N K k n i j a q D E : ℕ}
variable {R x y L M : ℤ} {f : Fin 4 → ℤ}
variable {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

lemma relative {b r : ℕ} (p : N< a) (t : N< q) (z : 0< N)
    (h : b*r^2+1=(a+1)*(q^2+q+1)) :
    N*(b*r^2) ≤ (N+5)*(a*q^2) := by
  have j : N*(q^2+q+1) ≤ (N+2)*q^2 := by
    nlinarith only [Nat.mul_le_mul_right q t.le,t,Nat.le_self_pow (by decide : (2:ℕ)≠0) q]
  have k : N*(a+1) ≤ (N+1)*a := by nlinarith
  apply le_of_mul_le_mul_left _ z
  have s : (N+1)*(N+2)≤ N*(N+5) := by nlinarith
  nlinarith only [Nat.mul_le_mul k j, Nat.mul_le_mul_right (a*q^2) s,
    congrArg (fun x => N^2*x) h]

lemma slow (p : Quintic N K A Y) (v : j≤ K) (z : 0< N) (l : 10*j≤ N) :
    N*state A Y j≤(N+10*j)*state A Y 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := ih (by omega) (by omega)
    obtain ⟨_,_,_,_,_,a,q,_⟩ := p.1 j (by omega)
    have t : N*state A Y (j+1) ≤ (N+5)*state A Y j := relative a q z (p.2 j v)
    have f : state A Y j≤2*state A Y 0 := by
      apply le_of_mul_le_mul_left _ z
      rw [←mul_assoc]
      exact h.trans (Nat.mul_le_mul_right _ (by omega))
    nlinarith only [h,t,f]

lemma twice (p : Quintic N K A Y) (v : j≤ K) (z : 0< N) (l : 10*j≤ N) :
    state A Y j≤2*state A Y 0 := by
  apply le_of_mul_le_mul_left _ z
  rw [←mul_assoc]
  exact (slow p v z l).trans (Nat.mul_le_mul_right _ (by omega))

#print axioms relative
#print axioms slow
#print axioms twice
end
end SigmaPhalarope

/- The common denominator estimate already places the entire initial segment inside the slow range. -/

namespace SigmaPhalarope
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaPetrel (Point)
open SigmaRazorbill (Related realize rows row)
open SigmaRedpoll (Fitted common_fit fromRow long)
variable {N K k n i j a q D E : ℕ}
variable {R x y L M : ℤ} {f : Fin 4 → ℤ}
variable {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

lemma early (m : ℕ) : 10*fromRow m ≤ 1000^(2^(m+3)) := by
  induction m with
  | zero => norm_num [fromRow,SigmaRedpoll.skip,SigmaLoft.stride]
  | succ m ih =>
    have v : 10*fromRow (m+1) ≤ 2*(10*fromRow m) := by
      unfold fromRow SigmaRedpoll.skip SigmaLoft.stride
      omega
    apply (v.trans (Nat.mul_le_mul_left _ ih)).trans
    have s : 2≤1000^(2^(m+3)) := le_trans (by decide : 2≤1000)
      (le_self_pow₀ (by decide) (by positivity))
    rw [show m.succ+3=m+3+1 by omega, pow_succ 2 (m+3),pow_mul,pow_two]
    exact Nat.mul_le_mul_right _ s

lemma initial (p : Quintic N K A Y) (g : 8≤ D) (b : D^2048 ≤ N)
    (c : ∀ i< K,Related D (Y i) (Y (i+1))) (l : long m+2< K) :
    N^(4*2^m) < N*state A Y 0^(2^m) := by
  have y : 0< N := lt_of_lt_of_le (pow_pos (show 0< D by omega) 2048) b
  rcases le_or_gt (state A Y 0) (N^4) with f|f
  · obtain ⟨a,E,e,t⟩ := shrink p g b c ⟨0,by omega,margin p g b f⟩ l
    have j : fromRow m ≤ long m :=
      Nat.add_le_add_left (le_trans (by decide : 4≤5) (show 5≤ SigmaRedpoll.margin from
        le_max_left ..)) _
    have k : fromRow m+2 < K := (Nat.add_le_add_right j 2).trans_lt l
    have r := p.1 (fromRow m) (by omega)
    have z := reaches r.2.2.2.2.2.2.1 (t _ le_rfl k)
    have s := twice p (show fromRow m ≤ K by omega) y ((early m).trans a)
    have u : (2:ℕ)^(2^(m+1))≤ N := by
      apply le_trans _ a
      apply le_trans (Nat.pow_le_pow_left (by decide : (2:ℕ)≤1000) _)
      exact Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact pay (z.trans_le (Nat.mul_le_mul_left _ s)) e u
  rw [pow_mul]
  exact (Nat.pow_lt_pow_left f (by positivity : (2:ℕ)^m ≠ 0)).trans_le
    (Nat.le_mul_of_pos_left _ y)

theorem fourth (p : Quintic N K A Y) (g : 8≤ D) (b : D^2048 ≤ N)
    (c : ∀ i< K,Related D (Y i) (Y (i+1))) (l : long m+2< K) (j : i≤ K) :
    N^(4*2^m) < N*(A i*Y i^2)^(2^m) :=
  (initial p g b c l).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (growth p j).1 _))

#print axioms early
#print axioms initial
#print axioms fourth
end
end SigmaPhalarope

/- One fourth-power deficit forces an edge with no small affine relation. -/

namespace SigmaPhalarope
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaAffineLift (Model Track Quintic Change graph cubic)
open SigmaPetrel (Point)
open SigmaRazorbill (Related realize rows row)
open SigmaRedpoll (Fitted common_fit fromRow long)
variable {N K k n i j a q D E : ℕ}
variable {R x y L M : ℤ} {f : Fin 4 → ℤ}
variable {s : ℕ → ℚ} {T : ℕ → ℚ[X]} {A Y : ℕ → ℕ} {m : ℕ}

theorem escape (p : Quintic N K A Y) (g : 8≤ D) (b : D^2048 ≤ N)
    (l : long m+2< K) (j : i≤ K) (r : N*(A i*Y i^2)^(2^m)≤ N^(4*2^m)) :
    ∃ u< K,∀ c d v : ℤ, c≠0 → d≠0 → |c|≤ D → |d|≤ D → |v|≤ D →
      d*Y (u+1) ≠ c*Y u+v := by
  by_contra! h
  have t (u : ℕ) (l : u< K) : Related D (Y u) (Y (u+1)) := by
    obtain ⟨c,d,v,x,y,z,f,g,k⟩ := h u l
    exact ⟨c,v,d,x,y,z,g,f,k⟩
  exact r.not_gt (fourth p g b t l j)

#print axioms escape
end
end SigmaPhalarope
