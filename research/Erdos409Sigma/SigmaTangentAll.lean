import Mathlib

/-! The differential of the two sides of a prime transition and an integral volume identity. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

def phi (q : R) := q^2+q+1
def slope (q a : R) := (a+1)*(2*q+1)

abbrev Vec (R : Type) := Fin 3 → R

def tang (q a r b : R) (Q A S B : Vec R) :=
  ∀ j, phi q*A j+slope q a*Q j=r^2*B j+2*b*r*S j

def vol (Q A S : Vec R) :=
  Q 0*(A 1*S 2-A 2*S 1)+Q 1*(A 2*S 0-A 0*S 2)+Q 2*(A 0*S 1-A 1*S 0)

lemma vol_swap (Q A S : Vec R) : vol Q A S = -vol S A Q := by
  unfold vol
  ring

lemma transfer {q a r b : R} {Q A S B : Vec R} (h : tang q a r b Q A S B) :
    phi q*vol Q A S = r^2*vol Q B S := by
  unfold vol
  linear_combination
    (Q 2*S 1-Q 1*S 2)*h 0 + (Q 0*S 2-Q 2*S 0)*h 1 + (Q 1*S 0-Q 0*S 1)*h 2

lemma tail_gain {q a r b : R} {Q A S B : Vec R} (h : tang q a r b Q A S B)
    (V : Vec R) : r ∣ phi q*vol V A Q := by
  refine ⟨r*vol V B Q+2*b*vol V S Q,?_⟩
  unfold vol
  linear_combination
    (V 2*Q 1-V 1*Q 2)*h 0 + (V 0*Q 2-V 2*Q 0)*h 1 + (V 1*Q 0-V 0*Q 1)*h 2

lemma separated {q a r b : R} (e : b*r^2+1=(a+1)*phi q) : IsCoprime (phi q) r := by
  refine ⟨a+1,-b*r,?_⟩
  linear_combination -e

#print axioms vol_swap
#print axioms transfer
#print axioms tail_gain
#print axioms separated
end
end SigmaTangent

/-! A factor r² comes from the current base. One further factor comes from its successor. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

theorem two {q a r b z c : R} {Q A S B Z C : Vec R}
    (first : b*r^2+1=(a+1)*phi q) (second : c*z^2+1=(b+1)*phi r)
    (sep : IsCoprime (phi q) z)
    (u : tang q a r b Q A S B) (v : tang r b z c S B Z C) :
    r^2*z ∣ vol Q A S := by
  apply ((separated first).pow_right.mul_right sep).symm.dvd_of_dvd_mul_left
  rw [transfer u]
  exact mul_dvd_mul_left _ ((separated second).symm.dvd_of_dvd_mul_left (tail_gain v Q))

def box (M : ℤ) (v : Vec ℤ) := ∀ i, |v i| ≤ M

lemma bound_piece {M : ℤ} {Q A S : Vec ℤ} (u : box M Q) (v : box M A) (w : box M S)
    (i j k : Fin 3) :
    |Q i*(A j*S k-A k*S j)| ≤ 2*M^3 := by
  have m : 0≤ M := (abs_nonneg _).trans (u i)
  rw [abs_mul]
  calc
    _ ≤ M*(|A j*S k|+|A k*S j|) :=
      mul_le_mul (u i) (abs_sub _ _) (abs_nonneg _) m
    _ ≤ M*(M*M+M*M) := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul (v j) (w k) (abs_nonneg _) m)
        (mul_le_mul (v k) (w j) (abs_nonneg _) m)) m
    _ = _ := by ring

lemma bound {M : ℤ} {Q A S : Vec ℤ} (u : box M Q) (v : box M A) (w : box M S) :
    |vol Q A S| ≤ 6*M^3 := by
  unfold vol
  refine (abs_add_le _ _).trans (le_trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (bound_piece u v w 0 1 2)
      (bound_piece u v w 1 2 0))) (bound_piece u v w 2 0 1)) ?_)
  exact le_of_eq (by ring)

#print axioms two
#print axioms bound_piece
#print axioms bound
end
end SigmaTangent

/-! An integral frame at two successive transitions. The four directions hold one of the four prime observations fixed. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

structure Jet (R : Type) where
  x : R
  a : R
  y : R
  b : R
  z : R
  c : R

def moves (q a r b z c : R) (v : Jet R) :=
  phi q*v.a+slope q a*v.x=r^2*v.b+2*b*r*v.y ∧
  phi r*v.b+slope r b*v.y=z^2*v.c+2*c*z*v.z

structure Frame (q a r b z c d : R) (v : Fin 4 → Jet R) : Prop where
  first : b*r^2+1=(a+1)*phi q
  second : c*z^2+1=(b+1)*phi r
  sep : IsCoprime (phi q) z
  step : ∀ j, moves q a r b z c (v j)
  x0 : (v 0).x=0
  a0 : (v 0).a=d*r
  x1 : (v 1).x=d*r
  a1 : (v 1).a=0
  y2 : (v 2).y=0
  b2 : (v 2).b=d*z
  y3 : (v 3).y=d*z
  b3 : (v 3).b=0

def minor (v : Fin 4 → Jet R) (i j k : Fin 4) :=
  let f : Fin 3 → Fin 4 := ![i,j,k]
  vol (fun l => (v (f l)).x) (fun l => (v (f l)).a) (fun l => (v (f l)).y)

def bounded (M : ℤ) (v : Fin 4 → Jet ℤ) :=
  ∀ j, |(v j).x| ≤ M ∧ |(v j).a| ≤ M ∧ |(v j).y| ≤ M ∧ |(v j).b| ≤ M

lemma Frame.divides {q a r b z c d : R} {v : Fin 4 → Jet R}
    (h : Frame q a r b z c d v) (i j k : Fin 4) :
    r^2*z ∣ minor v i j k := by
  let f : Fin 3 → Fin 4 := ![i,j,k]
  exact two (B := fun l => (v (f l)).b) (Z := fun l => (v (f l)).z)
    (C := fun l => (v (f l)).c) h.first h.second h.sep
    (fun l => (h.step _).1) (fun l => (h.step _).2)

lemma bounded.minor_le {M : ℤ} {v : Fin 4 → Jet ℤ} (h : bounded M v) (i j k : Fin 4) :
    |minor v i j k| ≤ 6*M^3 := by
  unfold minor
  exact bound (fun _ => (h _).1) (fun _ => (h _).2.1) (fun _ => (h _).2.2.1)

#print axioms Frame.divides
#print axioms bounded.minor_le
end
end SigmaTangent

/-! Cofactor expansion converts a nonzero minor into a relation between four integers of quadratic size. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

variable {q a r b z c d : R} {v : Fin 4 → Jet R}

lemma expansion (v : Fin 4 → Jet R) (P G : R) :
    minor v 1 2 3*(P*(v 0).a+G*(v 0).x) -
    minor v 0 2 3*(P*(v 1).a+G*(v 1).x) +
    minor v 0 1 3*(P*(v 2).a+G*(v 2).x) -
    minor v 0 1 2*(P*(v 3).a+G*(v 3).x) = 0 := by
  simp [minor,vol]
  ring

lemma Frame.eqn [IsDomain R] (h : Frame q a r b z c d v) (dr : d*r ≠ 0) :
    minor v 1 2 3*phi q-minor v 0 2 3*slope q a+
    minor v 0 1 3*(r*z)-minor v 0 1 2*(2*b*z) = 0 := by
  have e := expansion v (phi q) (slope q a)
  rw [(h.step 2).1,(h.step 3).1,h.x0,h.a0,h.x1,h.a1,h.y2,h.b2,h.y3,h.b3] at e
  apply mul_left_cancel₀ dr
  linear_combination e

def relation (q a r b z L : ℤ) :=
  ∃ i j k l : ℤ, |i|≤ L ∧ |j|≤ L ∧ |k|≤ L ∧ |l|≤ L ∧
    ¬(i=0 ∧ j=0 ∧ k=0 ∧ l=0) ∧
    i*phi q-j*slope q a+k*(r*z)-l*(2*b*z)=0

lemma small_factor {u w v M N : ℤ} (nv : 0< N) (x : N^3≤ v) (small : |u|≤6*(M*N)^3)
    (e : u=v*w) : |w|≤6*M^3 := by
  rw [e,abs_mul,abs_of_pos (show 0< v from lt_of_lt_of_le (by positivity) x)] at small
  apply le_of_mul_le_mul_left _ (show 0< N^3 by positivity)
  calc
    _ ≤ v*|w| := mul_le_mul_of_nonneg_right x (abs_nonneg _)
    _ ≤ _ := small.trans (le_of_eq (by ring))

#print axioms expansion
#print axioms Frame.eqn
#print axioms small_factor
end
end SigmaTangent

/-! If there is no short relation then the four directions have rank at most two in the first three coordinates. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

def flat (v : Fin 4 → Jet R) :=
  minor v 1 2 3=0 ∧ minor v 0 2 3=0 ∧ minor v 0 1 3=0 ∧ minor v 0 1 2=0

variable {q a r b z c d M N : ℤ} {v : Fin 4 → Jet ℤ}

theorem Frame.flat_of (h : Frame q a r b z c d v)
    (np : 0< N) (nr : N≤ r) (nz : N≤ z) (dm : d ≠ 0)
    (small : bounded (M*N) v) (none : ¬relation q a r b z (6*M^3)) : flat v := by
  have sz : N^3 ≤ r^2*z := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ np.le nr 2) nz np.le (sq_nonneg _)
  have rp := np.trans_le nr
  have m := h.eqn (mul_ne_zero dm rp.ne')
  obtain ⟨i,e⟩ := h.divides 1 2 3
  obtain ⟨j,f⟩ := h.divides 0 2 3
  obtain ⟨k,g⟩ := h.divides 0 1 3
  obtain ⟨l,t⟩ := h.divides 0 1 2
  rw [e,f,g,t] at m
  have eq : i*phi q-j*slope q a+k*(r*z)-l*(2*b*z)=0 := by
    apply mul_left_cancel₀ (show r^2*z ≠ 0 by have := np.trans_le nz; positivity)
    linear_combination m
  have all : i=0 ∧ j=0 ∧ k=0 ∧ l=0 := by
    by_contra bad
    exact none ⟨i,j,k,l,small_factor np sz (small.minor_le ..) e,
      small_factor np sz (small.minor_le ..) f,small_factor np sz (small.minor_le ..) g,
      small_factor np sz (small.minor_le ..) t,bad,eq⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := all
  simp [flat,e,f,g,t]

#print axioms Frame.flat_of
end
end SigmaTangent

/-! Change of two-dimensional area between the two rows in a flat frame. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

variable {q a r b z c d : R} {v : Fin 4 → Jet R}

def area (v : Fin 4 → Jet R) := (v 0).y*(v 1).b - (v 1).y*(v 0).b

lemma Frame.area_dvd (h : Frame q a r b z c d v) : z ∣ area v := by
  apply (separated h.second).symm.dvd_of_dvd_mul_left
  refine ⟨(v 0).y*(z*(v 1).c+2*c*(v 1).z)-(v 1).y*(z*(v 0).c+2*c*(v 0).z),?_⟩
  unfold area
  linear_combination (v 0).y*(h.step 1).2 - (v 1).y*(h.step 0).2

variable [IsDomain R]

lemma Frame.scales (h : Frame q a r b z c d v) (rp : r ≠ 0) :
    d*phi q=r*(v 0).b+2*b*(v 0).y ∧
    d*slope q a=r*(v 1).b+2*b*(v 1).y ∧
    phi q*(v 2).a+slope q a*(v 2).x=r^2*(d*z) := by
  have u := (h.step 0).1
  have w := (h.step 1).1
  have p := (h.step 2).1
  rw [h.a0,h.x0] at u
  rw [h.a1,h.x1] at w
  rw [h.b2,h.y2] at p
  refine ⟨?_,?_,by linear_combination p⟩
  · apply mul_left_cancel₀ rp
    linear_combination u
  · apply mul_left_cancel₀ rp
    linear_combination w

lemma Frame.reverse (h : Frame q a r b z c d v) (rp : r ≠ 0) (dp : d ≠ 0)
    (zero : minor v 0 1 2=0) :
    area v*(v 2).x=(v 0).y*r*d^2*z ∧
    area v*(v 2).a= -(v 1).y*r*d^2*z := by
  obtain ⟨p,g,s⟩ := h.scales rp
  have f : (v 0).y*(v 2).a+(v 1).y*(v 2).x=0 := by
    simp [minor,vol,h.x0,h.a0,h.x1,h.a1,h.y2] at zero
    apply mul_left_cancel₀ (mul_ne_zero dp rp)
    linear_combination zero
  have l : (v 0).b*(v 2).a+(v 1).b*(v 2).x=r*d^2*z := by
    apply mul_left_cancel₀ rp
    linear_combination d*s - (v 2).a*p - (v 2).x*g - 2*b*f
  unfold area
  constructor
  · linear_combination (v 0).y*l - (v 0).b*f
  · linear_combination (v 1).b*f - (v 1).y*l

#print axioms Frame.area_dvd
#print axioms Frame.scales
#print axioms Frame.reverse
end
end SigmaTangent

/-! When the intermediate base does not divide the area, the third direction gives a short relation on its own. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

variable {q a r b z c d : R} {v : Fin 4 → Jet R}

lemma Frame.area_ne [IsDomain R] (h : Frame q a r b z c d v)
    (rp : r ≠ 0) (zp : z ≠ 0) (nd : ¬ r ∣ d) (zero : minor v 0 1 2=0) :
    area v ≠ 0 := by
  have dp : d ≠ 0 := by rintro rfl; exact nd (dvd_zero _)
  intro e
  have t := (h.reverse rp dp zero).1
  have u : (v 0).y = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero rp (pow_ne_zero 2 dp)) zp)
    rw [zero_mul]
    rw [e,zero_mul] at t
    linear_combination -t
  apply nd
  apply (separated h.first).symm.dvd_of_dvd_mul_right
  rw [(h.scales rp).1,u,mul_zero,add_zero]
  exact dvd_mul_right ..

lemma quotient {L M N r : ℤ} (np : 0< N) (nr : N≤ r) (b : |r*L|≤ M*N) : |L|≤ M := by
  rw [abs_mul,abs_of_pos (np.trans_le nr),mul_comm M N] at b
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right nr (abs_nonneg L)).trans b) np

variable {q a r b z c d M N : ℤ} {v : Fin 4 → Jet ℤ}

lemma Frame.exceptional (h : Frame q a r b z c d v) (prime : Prime r) (np : 0< N)
    (nr : N≤ r) (dp : d≠0) (small : bounded (M*N) v)
    (zero : minor v 0 1 2=0) (bad : ¬ r ∣ area v) : relation q a r b z M := by
  have rp := (np.trans_le nr).ne'
  have cop := prime.coprime_iff_not_dvd.mpr bad
  obtain ⟨e,f⟩ := h.reverse rp dp zero
  obtain ⟨i,ie⟩ := cop.dvd_of_dvd_mul_left (show r ∣ area v*(v 2).a by
    rw [f]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
  obtain ⟨j,je⟩ := cop.dvd_of_dvd_mul_left (show r ∣ area v*(v 2).x by
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _)
  have ib := quotient (L := i) np nr (show |r*i|≤ M*N by rw [←ie];exact (small 2).2.1)
  have jb := quotient (L := j) np nr (show |r*j|≤ M*N by rw [←je];exact (small 2).1)
  have db := quotient (L := d) np nr (show |r*d|≤ M*N by rw [mul_comm,←h.a0];exact (small 0).2.1)
  refine ⟨i,-j,-d,0,ib,by rwa [abs_neg],by rwa [abs_neg],by rw [abs_zero];exact (abs_nonneg _).trans db,?_,?_⟩
  · rintro ⟨_,_,dd,_⟩
    exact dp (neg_eq_zero.mp dd)
  · have m := (h.scales rp).2.2
    rw [ie,je] at m
    apply mul_left_cancel₀ rp
    linear_combination m

#print axioms Frame.area_ne
#print axioms quotient
#print axioms Frame.exceptional
end
end SigmaTangent

/-! For normalized integral directions, either there is a short equation or the area is a small nonzero multiple of the product of the next bases. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

variable {q a r b z c d M N : ℤ} {v : Fin 4 → Jet ℤ}

lemma relation.increase {K L : ℤ} (e : relation q a r b z K) (l : K≤ L) :
    relation q a r b z L := by
  obtain ⟨i,j,k,t,hi,hj,hk,ht,ne,eq⟩ := e
  exact ⟨i,j,k,t,hi.trans l,hj.trans l,hk.trans l,ht.trans l,ne,eq⟩

lemma bounded.area_le {H : ℤ} (h : bounded H v) : |area v|≤2*H^2 := by
  have u : 0≤ H := (abs_nonneg _).trans (h 0).1
  unfold area
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul (h 0).2.2.1 (h 1).2.2.2 (abs_nonneg _) u)
    (mul_le_mul (h 1).2.2.1 (h 0).2.2.2 (abs_nonneg _) u)).trans (le_of_eq (by ring))

theorem Frame.alternative (h : Frame q a r b z c d v) (prime : Prime r)
    (np : 0< N) (nr : N≤ r) (nz : N≤ z) (mp : 0< M)
    (nd : ¬ r ∣ d) (cop : IsCoprime r z) (small : bounded (M*N) v) :
    relation q a r b z (6*M^3) ∨
    (flat v ∧ ∃ k : ℤ, k ≠ 0 ∧ |k|≤2*M^2 ∧ area v=r*z*k) := by
  by_cases yes : relation q a r b z (6*M^3)
  · exact Or.inl yes
  right
  have dp : d ≠ 0 := by rintro rfl; exact nd (dvd_zero _)
  have low := h.flat_of np nr nz dp small yes
  have dv : r ∣ area v := by
    by_contra bad
    apply yes
    apply (h.exceptional prime np nr dp small low.2.2.2 bad).increase
    have mm : 1≤ M^2 := one_le_pow₀ (by omega : 1≤ M)
    nlinarith
  obtain ⟨k,e⟩ := cop.mul_dvd dv h.area_dvd
  refine ⟨low,k,fun zero => ?_,?_,e⟩
  · apply h.area_ne (np.trans_le nr).ne' (np.trans_le nz).ne' nd low.2.2.2
    rw [e,zero,mul_zero]
  · have l := small.area_le
    have rp := np.trans_le nr
    have zp := np.trans_le nz
    rw [e,abs_mul,abs_of_pos (mul_pos rp zp)] at l
    apply le_of_mul_le_mul_left _ (mul_pos np np)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul nr nz np.le rp.le)
      (abs_nonneg k)).trans (l.trans (le_of_eq (by ring)))

#print axioms relation.increase
#print axioms bounded.area_le
#print axioms Frame.alternative
end
end SigmaTangent

/-! An exceptional relation forces one of a short family of congruences at the second output base. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

variable {q a r b z c d M N : ℤ} {v : Fin 4 → Jet ℤ}

def observed (q a z L : ℤ) :=
  ∃ i j : ℤ, |i|≤ L ∧ |j|≤ L ∧ ¬(i=0 ∧ j=0) ∧ z ∣ i*phi q-j*slope q a

lemma relation.residue {L : ℤ} (h : relation q a r b z L)
    (big : L< r) (cop : IsCoprime r (2*b)) (zp : z≠0) :
    observed q a z L := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,ne,e⟩ := h
  have rp := lt_of_le_of_lt ((abs_nonneg _).trans hi) big
  refine ⟨i,j,hi,hj,?_,⟨l*(2*b)-k*r,by linear_combination e⟩⟩
  rintro ⟨rfl,rfl⟩
  have u : (2*b)*l=r*k := by
    apply mul_right_cancel₀ zp
    linear_combination -e
  have dl : r ∣ l := cop.dvd_of_dvd_mul_left (u ▸ dvd_mul_right ..)
  have el : l=0 := by
    by_contra bad
    have le := Int.le_of_dvd (abs_pos.mpr bad) (show r ∣ |l| from by
      rcases le_total 0 l with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg])
    exact (hl.trans_lt big).not_ge le
  apply ne
  rw [el,mul_zero] at u
  exact ⟨rfl,rfl,(mul_eq_zero.mp u.symm).resolve_left rp.ne',el⟩

def cross (q r i j : R) :=
  i*phi q^2*phi r+j*(2*q+1)*((r^2-1)*phi r-r^2)

lemma eliminate {q a r b z c i j : R} (first : b*r^2+1=(a+1)*phi q)
    (second : c*z^2+1=(b+1)*phi r) (u : z ∣ i*phi q-j*slope q a) :
    z ∣ cross q r i j := by
  obtain ⟨w,e⟩ := u
  refine ⟨phi q*phi r*w+j*(2*q+1)*r^2*c*z,?_⟩
  unfold slope at e
  unfold cross
  linear_combination phi q*phi r*e - j*(2*q+1)*phi r*first - j*(2*q+1)*r^2*second

#print axioms relation.residue
#print axioms eliminate
end
end SigmaTangent

/-! The alternative using only the three bases in the congruence branch. -/

namespace SigmaTangent
noncomputable section
open scoped Classical

variable {R : Type} [CommRing R]

variable {q a r b z c d M N : ℤ} {v : Fin 4 → Jet ℤ}

theorem Frame.classify (h : Frame q a r b z c d v) (prime : Prime r)
    (np : 0< N) (nr : N≤ r) (nz : N≤ z) (mp : 0< M)
    (nd : ¬ r ∣ d) (cop : IsCoprime r z) (small : bounded (M*N) v)
    (room : 6*M^3< r) (odd : IsCoprime r (2*b)) :
    (∃ i j : ℤ, |i|≤6*M^3 ∧ |j|≤6*M^3 ∧ ¬(i=0 ∧ j=0) ∧
      z ∣ i*phi q-j*slope q a ∧ z ∣ cross q r i j) ∨
    (flat v ∧ ∃ k : ℤ, k ≠ 0 ∧ |k|≤2*M^2 ∧ area v=r*z*k) := by
  rcases h.alternative prime np nr nz mp nd cop small with u|u
  · obtain ⟨i,j,hi,hj,ne,div⟩ := u.residue room odd (np.trans_le nz).ne'
    exact Or.inl ⟨i,j,hi,hj,ne,div,eliminate h.first h.second div⟩
  exact Or.inr u

#print axioms Frame.classify
end
end SigmaTangent
