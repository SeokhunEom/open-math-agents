import SigmaSmallStepsAll

/-! Cancelling the leading terms of two equal-degree polynomials leaves one fewer coefficient. For quadratics, a shared value and derivative then give equality. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}

lemma drop (h : P.natDegree=d+1) (g : Q.natDegree=d+1)
    (a : P.leadingCoeff=Q.leadingCoeff) : (P-Q).natDegree≤ d := by
  have p : P≠0 := SigmaTurning.nz_polynomial (by omega)
  have q : Q≠0 := SigmaTurning.nz_polynomial (by omega)
  by_cases e : P-Q=0
  · rw [e,natDegree_zero];omega
  have b : P.degree=Q.degree := by rw [degree_eq_natDegree p,degree_eq_natDegree q,h,g]
  have y := degree_sub_lt_left b p a
  rw [degree_eq_natDegree p,h] at y
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt e).mpr y)

lemma affine (h : P.natDegree≤1) :
    P=C (P.coeff 1)*X+C (P.coeff 0) := eq_X_add_C_of_natDegree_le_one h

lemma linear_derivative (h : P.natDegree≤1) (w : ℚ) :
    (derivative P).eval w=P.coeff 1 := by
  conv_lhs => rw [affine h,derivative_add,derivative_C_mul_X,derivative_C,add_zero,eval_C]

lemma tangent (h : P.natDegree≤1) (e : P.eval w=0) (a : (derivative P).eval w=0) : P=0 := by
  rw [linear_derivative h] at a
  have j := affine h
  rw [a,map_zero,zero_mul,zero_add] at j
  rw [j,eval_C] at e
  rw [j,e,map_zero]

lemma same (h : P.natDegree=2) (g : Q.natDegree=2) (a : P.leadingCoeff=Q.leadingCoeff)
    (e : P.eval w=Q.eval w) (b : (derivative P).eval w=(derivative Q).eval w) :
    P=Q := by
  exact sub_eq_zero.mp (tangent (drop h g a) (w:=w)
    (by rw [eval_sub,e,sub_self]) (by rw [derivative_sub,eval_sub,b,sub_self]))

lemma root (h : P.natDegree=1) : ∃ w : ℚ,P.eval w=0 := by
  have k : P.coeff 1≠0 := by
    rw [←h,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (SigmaTurning.nz_polynomial (by omega))
  refine ⟨-P.coeff 0/P.coeff 1,?_⟩
  have a (t : ℚ) : P.eval t=P.coeff 1*t+P.coeff 0 := by
    conv_lhs => rw [affine h.le,eval_add,eval_mul,eval_C,eval_X,eval_C]
  rw [a,mul_div_cancel₀ _ k,neg_add_cancel]

#print axioms drop
#print axioms affine
#print axioms linear_derivative
#print axioms tangent
#print axioms same
#print axioms root
end
end SigmaLocalShape

/-! If the next base vanishes at a rational point, the output has a double zero there. Record the resulting value and derivative constraints in both possible orientations. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}

lemma phi_pos (a : ℚ) : 0< a^2+a+1 := by nlinarith [sq_nonneg (a+1/2)]

lemma at_root (e : start g=finish f) (j : g.1.eval w=0) :
    (f.2.eval w+1)*(f.1.eval w^2+f.1.eval w+1)=1 := by
  apply SigmaSmallSteps.contact
  rw [←e,start,eval_mul,eval_pow,j];ring

lemma slope (e : start g=finish f) (j : g.1.eval w=0) :
    (derivative f.2).eval w*(f.1.eval w^2+f.1.eval w+1)+
      (f.2.eval w+1)*(2*f.1.eval w+1)*(derivative f.1).eval w=0 := by
  have h := congrArg (fun P : ℚ[X] => (derivative P).eval w) e
  simp only [start,finish,derivative_sub,derivative_mul,derivative_add,derivative_one,
    derivative_pow,eval_zero,eval_add,eval_sub,eval_mul,eval_one,eval_pow,eval_C,j,
    Nat.cast_ofNat,show 2-1=1 by decide,pow_one] at h
  linear_combination -h

lemma no_vertex (e : start g=finish f) (j : g.1.eval w=0) (a : f.2.natDegree=1) :
    2*f.1.eval w+1≠0 := by
  intro n
  have h := slope e j
  rw [n,mul_zero,zero_mul,add_zero,linear_derivative a.le] at h
  have z := (mul_eq_zero.mp h).resolve_right (phi_pos _).ne'
  rw [←a,coeff_natDegree] at z
  exact (leadingCoeff_ne_zero.mpr (SigmaTurning.nz_polynomial (by omega : 0< f.2.natDegree))) z

lemma cofactor (e : start g=finish f) (v : start g'=finish f') (b : f.1=f'.1)
    (j : g.1.eval w=0) (k : g'.1.eval w=0) :
    f.2.eval w=f'.2.eval w ∧ (derivative f.2).eval w=(derivative f'.2).eval w := by
  have y := at_root e j
  rw [b] at y
  have m := (phi_pos (f'.1.eval w)).ne'
  have l := add_right_cancel (mul_right_cancel₀ m (y.trans (at_root v k).symm))
  have i := slope e j
  rw [b,l] at i
  exact ⟨l,mul_right_cancel₀ m (add_right_cancel (i.trans (slope v k).symm))⟩

#print axioms phi_pos
#print axioms at_root
#print axioms slope
#print axioms no_vertex
#print axioms cofactor
end
end SigmaLocalShape

/-! A reverse row has a quadratic base and a linear cofactor. Given the cofactor and the next linear base, a single sign at that base's zero determines the quadratic once the leading coefficient is specified. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}

def side (f : Frame) (w : ℚ) := decide (0≤2*f.1.eval w+1)

lemma side_eq (e : α^2+α+1=β^2+β+1)
    (k : decide (0≤2*α+1)=decide (0≤2*β+1)) : α=β := by
  have a : (α-β)*(α+β+1)=0 := by linear_combination e
  rcases mul_eq_zero.mp a with h|h
  · exact sub_eq_zero.mp h
  by_cases s : 0≤2*α+1
  · rw [decide_eq_true s,eq_comm,decide_eq_true_eq] at k
    linarith
  rw [decide_eq_false s,eq_comm,decide_eq_false_iff_not] at k
  linarith

theorem reverse_eq (e : start g=finish f) (v : start g'=finish f')
    (b : f.2=f'.2) (j : g.1.eval w=0) (k : g'.1.eval w=0) (a : f.2.natDegree=1)
    (d : f.1.natDegree=2) (t : f'.1.natDegree=2)
    (l : f.1.leadingCoeff=f'.1.leadingCoeff) (u : side f w=side f' w) : f=f' := by
  have y := at_root e j
  have p : f.2.eval w+1≠0 := left_ne_zero_of_mul (y.symm ▸ one_ne_zero)
  have c := at_root v k
  rw [←b] at c
  have r : f.1.eval w=f'.1.eval w := side_eq (mul_left_cancel₀ p (y.trans c.symm)) u
  have i := slope v k
  rw [←b,←r] at i
  have h := mul_left_cancel₀ (mul_ne_zero p (no_vertex e j a))
    (add_left_cancel ((slope e j).trans i.symm))
  exact Prod.ext (same d t l r h) b

#print axioms side_eq
#print axioms reverse_eq
end
end SigmaLocalShape

/-! A polynomial of degree at most two with a double zero is a constant multiple of the square of any linear polynomial vanishing there. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}

lemma cancel_top (h : P.natDegree≤2) (g : Q.natDegree≤2) (e : P.coeff 2=Q.coeff 2) :
    (P-Q).natDegree≤1 := by
  have b := natDegree_sub_le P Q
  by_contra! l
  have j : (P-Q).natDegree=2 := by omega
  have p : (P-Q)≠0 := SigmaTurning.nz_polynomial (by omega)
  have c := leadingCoeff_ne_zero.mpr p
  rw [←coeff_natDegree,j,coeff_sub,e,sub_self] at c
  exact c rfl

lemma double (h : P.natDegree≤2) (g : Q.natDegree=1)
    (e : P.eval w=0) (r : (derivative P).eval w=0) (k : Q.eval w=0) :
    ∃ c : ℚ,P=C c*Q^2 := by
  have b : (Q^2).natDegree=2 := by rw [natDegree_pow,g,mul_one]
  have d : (Q^2).coeff 2≠0 := by
    rw [show (Q^2).coeff 2=(Q^2).leadingCoeff from by rw [←coeff_natDegree,b]]
    exact leadingCoeff_ne_zero.mpr (SigmaTurning.nz_polynomial (by omega))
  let c := P.coeff 2/(Q^2).coeff 2
  have p : (C c*Q^2).natDegree≤2 := (natDegree_C_mul_le _ _).trans b.le
  have v : P.coeff 2=(C c*Q^2).coeff 2 := by
    rw [coeff_C_mul,div_mul_cancel₀ _ d]
  refine ⟨c,sub_eq_zero.mp (tangent (cancel_top h p v) (w:=w) ?_ ?_)⟩
  · rw [eval_sub,e,eval_mul,eval_pow,k];ring
  simp only [derivative_sub,derivative_mul,derivative_C,derivative_pow,eval_sub,
    eval_add,eval_zero,eval_mul,eval_pow,k,r,show 2-1=1 by decide]
  ring

#print axioms cancel_top
#print axioms double
end
end SigmaLocalShape

/-! For a cubic cofactor followed by another linear base, two vanishing conditions determine the cofactor up to a constant multiple of the next square. A common zero in the third row eliminates that multiple. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}

lemma difference (e : start g=finish f) (v : start g'=finish f')
    (b : f.1=f'.1) (r : g.1=g'.1) :
    (g.2-g'.2)*g.1^2=(f.2-f'.2)*(f.1^2+f.1+1) := by
  unfold start finish at e v
  rw [←b,←r] at v
  linear_combination e-v

lemma last (r : g.1=g'.1) (a : start u₀=finish g) (b : start v₀=finish g')
    (p : Pick u₀ P) (q : Pick v₀ P) :
    ∃ t : ℚ,g.2.eval t=g'.2.eval t := by
  obtain ⟨t,y⟩ := root p.1
  have e := SigmaSmallSteps.contact (SigmaSmallSteps.next_zero a p y)
  have u := SigmaSmallSteps.contact (SigmaSmallSteps.next_zero b q y)
  rw [←r] at u
  exact ⟨t,add_right_cancel (mul_right_cancel₀ (phi_pos _).ne' (e.trans u.symm))⟩

theorem cubic_eq (e : start g=finish f) (v : start g'=finish f')
    (b : f.1=f'.1) (r : g.1=g'.1) (h : g.1.natDegree=1)
    (d : f.2.natDegree=3) (y : f'.2.natDegree=3)
    (l : f.2.leadingCoeff=f'.2.leadingCoeff)
    (a : start u₀=finish g) (z : start v₀=finish g')
    (p : Pick u₀ P) (q : Pick v₀ P) : f=f' := by
  obtain ⟨w,j⟩ := root h
  obtain ⟨i,k⟩ := cofactor e v b j (by rw [←r,j])
  obtain ⟨c,u⟩ := double (drop d y l) h (by rw [eval_sub,i,sub_self])
    (by rw [derivative_sub,eval_sub,k,sub_self]) j
  have m : g.2-g'.2=C c*(f.1^2+f.1+1) := by
    apply mul_right_cancel₀ (pow_ne_zero 2
      (SigmaTurning.nz_polynomial (by omega : 0< g.1.natDegree)))
    rw [difference e v b r,u]
    ring
  obtain ⟨t,o⟩ := last r a z p q
  have x := congrArg (eval t) m
  rw [eval_sub,o,sub_self,eval_mul,eval_C,eval_add,eval_add,eval_pow,eval_one] at x
  have j := (mul_eq_zero.mp x.symm).resolve_right (phi_pos _).ne'
  rw [j,map_zero,zero_mul] at u
  exact Prod.ext b (sub_eq_zero.mp u)

#print axioms difference
#print axioms last
#print axioms cubic_eq
end
end SigmaLocalShape

/-! For quintic rows there is exactly one linear coordinate. If the middle base is linear, the three linear coordinates, the first leading coefficients, the orientation and a sign determine the first row. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}

def Good (f : Frame) :=
  (f.1.natDegree=1 ∧ f.2.natDegree=3) ∨ (f.1.natDegree=2 ∧ f.2.natDegree=1)

def axis (f : Frame) := if f.1.natDegree=1 then f.1 else f.2

lemma Good.pick (y : Good f) : Pick f (axis f) := by
  unfold Good at y
  unfold axis
  split
  · exact ⟨by omega,.inl rfl⟩
  exact ⟨by omega,.inr rfl⟩

lemma Good.total (y : Good f) : total f=5 := by
  unfold Good at y
  unfold SigmaTurning.total
  omega

def center (P : ℚ[X]) := -(P.coeff 0)/P.coeff 1

lemma center_eq (a : P.natDegree=1) : P.eval (center P)=0 := by
  have k : P.coeff 1≠0 := by
    rw [←a,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (SigmaTurning.nz_polynomial (by omega))
  have e (t : ℚ) : P.eval t=P.coeff 1*t+P.coeff 0 := by
    conv_lhs => rw [affine a.le,eval_add,eval_mul,eval_C,eval_X,eval_C]
  rw [e,center,mul_div_cancel₀ _ k,neg_add_cancel]

theorem recover (e : start g=finish f) (v : start g'=finish f')
    (a : start u₀=finish g) (z : start v₀=finish g')
    (o : Good f) (o' : Good f') (p : Good u₀) (p' : Good v₀)
    (r : g.1=g'.1) (h : g.1.natDegree=1)
    (d : f.1.natDegree=f'.1.natDegree) (l : f.1.leadingCoeff=f'.1.leadingCoeff)
    (k : f.2.leadingCoeff=f'.2.leadingCoeff)
    (x : axis f=axis f') (t : axis u₀=axis v₀)
    (y : side f (center g.1)=side f' (center g'.1)) :
    f=f' := by
  unfold Good at o o'
  by_cases s : f.1.natDegree=1
  · have b : f.1=f'.1 := by simpa only [axis,←d,s,ite_true] using x
    exact cubic_eq e v b r h (by omega) (by omega) k a z p.pick (t.symm ▸ p'.pick)
  have b : f.2=f'.2 := by simpa only [axis,←d,s,ite_false] using x
  rw [←r] at y
  exact reverse_eq e v b (center_eq h) (by rw [←r];exact center_eq h)
    (by omega) (by omega) (by omega) l y

#print axioms Good.pick
#print axioms Good.total
#print axioms center_eq
#print axioms recover
end
end SigmaLocalShape

/-! Encode a triple by its three linear polynomials, the degrees and leading terms at its first row, and one sign. Only the middle row is required to have linear base. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}

abbrev Code := ℚ[X] × ℚ[X] × ℚ[X] × ℕ × ℚ × ℚ × Bool

def code (f g u : Frame) : Code :=
  (axis f,axis g,axis u,f.1.natDegree,f.1.leadingCoeff,f.2.leadingCoeff,side f (center g.1))

structure Triple (f g u : Frame) : Prop where
  left : Good f
  middle : g.1.natDegree=1
  last : Good u
  first : start g=finish f
  second : start u=finish g

theorem decode (a : Triple f g u₀) (b : Triple f' g' v₀)
    (h : code f g u₀=code f' g' v₀) : f=f' := by
  simp only [code,Prod.mk.injEq] at h
  obtain ⟨s,k,x,d,u,v,r⟩ := h
  have p : g.1=g'.1 := by simpa only [axis,a.middle,b.middle,ite_true] using k
  exact recover a.first b.first a.second b.second a.left b.left a.last b.last p a.middle d u v s x r

def move (z : ℤ) (P : ℚ[X]) := P.comp (X+C (z:ℚ))
def shift (z : ℤ) (f : Frame) : Frame := (move z f.1,move z f.2)

lemma move_eval (z : ℤ) (P : ℚ[X]) (t : ℚ) : (move z P).eval t=P.eval (t+z) := by
  rw [move,eval_comp,eval_add,eval_X,eval_C]

lemma move_deg (z : ℤ) (P : ℚ[X]) : (move z P).natDegree=P.natDegree := by
  rw [move,natDegree_comp,natDegree_X_add_C,mul_one]

lemma move_lc (z : ℤ) (P : ℚ[X]) : (move z P).leadingCoeff=P.leadingCoeff := by
  rw [move,leadingCoeff_comp (by rw [natDegree_X_add_C];decide),leadingCoeff_X_add_C,
    one_pow,mul_one]

lemma axis_shift (z : ℤ) (f : Frame) : axis (shift z f)=move z (axis f) := by
  simp only [axis,shift,move_deg]
  split <;> rfl

lemma Good.shifted (u : Good f) (z : ℤ) : Good (shift z f) := by
  simpa only [Good,shift,move_deg] using u

lemma translate_step (e : start g=finish f) (z : ℤ) :
    start (shift z g)=finish (shift z f) := by
  have h := congrArg (fun P : ℚ[X] => move z P) e
  simpa only [shift,move,start,finish,mul_comp,add_comp,pow_comp,sub_comp,one_comp] using h

#print axioms decode
#print axioms move_eval
#print axioms move_deg
#print axioms move_lc
#print axioms axis_shift
#print axioms Good.shifted
#print axioms translate_step
end
end SigmaLocalShape

/-! A linear coordinate with integral coefficients admits an integer translate whose constant coefficient is at most its slope in absolute value. Use rational coefficients throughout, recording integrality at each evaluation. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}

def Small (N : ℕ) (w : ℚ) := ∃ x : ℤ,w=(x:ℚ) ∧ x.natAbs≤ N

lemma Small.mono (a : Small M w) (b : M≤ N) : Small N w := by
  obtain ⟨x,e,h⟩ := a
  exact ⟨x,e,h.trans b⟩

def At (P : ℚ[X]) (z : ℤ) (N : ℕ) := Small N (P.eval (z:ℚ))

lemma at_int (m : Models F P) (z : ℤ) : P.eval (z:ℚ)=((F.eval z:ℤ):ℚ) := by
  rw [←m]
  exact eval_map_apply (Int.castRingHom ℚ) z

lemma reduce (l : s≠0) (x : ℤ) : ∃ z : ℤ,(s*z+x).natAbs≤ s.natAbs := by
  refine ⟨-(x/s),?_⟩
  rw [mul_neg]
  have := Int.emod_add_mul_ediv x s
  have := Int.emod_nonneg x l
  have := Int.emod_lt x l
  omega

lemma nearby (m : Models F P) (h : P.natDegree=1) (l : L≠0) (d : F.leadingCoeff∣L)
    (b : L.natAbs≤ B) : ∃ z : ℤ,At P z B := by
  obtain ⟨z,e⟩ := reduce (ne_zero_of_dvd_ne_zero l d) (F.coeff 0)
  refine ⟨z,_,?_,e.trans ((Int.natAbs_le_of_dvd_ne_zero d l).trans b)⟩
  rw [SigmaSmallSteps.affine_value m h,Int.cast_add,Int.cast_mul]

lemma distance (m : Models F P) (h : P.natDegree=1) (a : At P x M) (b : At P y N) :
    (x-y).natAbs≤ M+N := by
  obtain ⟨r,e,u⟩ := a
  obtain ⟨t,g,v⟩ := b
  rw [SigmaSmallSteps.affine_value m h] at e g
  have d : F.leadingCoeff*(x-y)=r-t := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination e-g
  have n : F.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr
    (by have := m.degree;intro z;rw [z,natDegree_zero] at this;omega)
  have i := Nat.le_mul_of_pos_left (x-y).natAbs (Int.natAbs_pos.mpr n)
  rw [←Int.natAbs_mul,d] at i
  omega

#print axioms Small.mono
#print axioms at_int
#print axioms reduce
#print axioms nearby
#print axioms distance
end
end SigmaLocalShape

/-! Bound the values of neighboring linear coordinates at the same integer. Each use of an affine relation costs at most one multiplication by the small parameter and one addition. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}

structure Bound (B : ℕ) (L : ℤ) : Prop where
  two : 2≤ B
  nz : L≠0
  height : L.natAbs≤ B
  error : 2*L.natAbs^5≤ B^2

lemma transmit (b : Bound B L) (h : Linked 5 L P Q) (m : Models F Q) (a : At P z M) :
    At Q z (B*M+B) := by
  obtain ⟨v,r,c,x,y,n,e⟩ := h
  obtain ⟨u,l,q⟩ := a
  have w := e (z:ℚ)
  rw [l,at_int m] at w
  have t : v*u-r*F.eval z=c := by exact_mod_cast w
  have k := Int.natAbs_le_of_dvd_ne_zero x b.nz
  have s := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (n.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k 5)).trans b.error))
  have i := Nat.le_mul_of_pos_left (F.eval z).natAbs
    (Int.natAbs_pos.mpr (ne_zero_of_dvd_ne_zero b.nz y))
  have j := Nat.mul_le_mul (k.trans b.height) q
  rw [←Int.natAbs_mul] at i j
  exact ⟨_,at_int m z,by omega⟩

lemma twice (h : 2≤ B) (j : 1≤ d) : B*B^d+B≤ B^(d+2) := by
  have u := Nat.le_self_pow (show d+1≠0 by omega) B
  rw [←pow_succ',pow_succ' B (d+1)]
  exact (show B^(d+1)+B≤2*B^(d+1) by omega).trans (Nat.mul_le_mul_right _ h)

lemma once (h : 2≤ B) : B*B+B≤ B^3 := by simpa using twice h (by decide : 1≤1)

lemma gap (h : 2≤ B) : B^3+B≤ B^4 := by
  have := Nat.le_self_pow (by decide : (3:ℕ)≠0) B
  rw [pow_succ' B 3]
  exact (show B^3+B≤2*B^3 by omega).trans (Nat.mul_le_mul_right _ h)

#print axioms transmit
#print axioms twice
#print axioms once
#print axioms gap
end
end SigmaLocalShape

/-! A quintic chain with no adjacent reverse rows has a usable middle row in each pair of consecutive positions. Translate each row by an integer that brings its linear coordinate close to zero. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}

structure Regular (K : ℕ) (Z : ℕ → Frame) : Prop where
  good : ∀ i≤ K,Good (Z i)
  step : ∀ i< K,start (Z (i+1))=finish (Z i)
  pair : ∀ i< K,(Z i).1.natDegree=1 ∨ (Z (i+1)).1.natDegree=1

structure Chain (K B : ℕ) (Z : ℕ → Frame) (L : ℤ) : Prop extends Regular K Z,Bound B L where
  integral : IntegralPath K Z L

def Centers (K B : ℕ) (Z : ℕ → Frame) (v : ℕ → ℤ) :=
  ∀ i≤ K,At (axis (Z i)) (v i) B

namespace Chain
variable (w₀ : Chain K B Z L)
include w₀

lemma axis_model (p : i≤ K) : ∃ J,Models J (axis (Z i)) ∧ J.leadingCoeff∣L := by
  obtain ⟨F,G,z⟩ := w₀.integral i p
  exact SigmaSmallSteps.choose_axis z (w₀.good i p).pick

lemma centers : ∃ v,Centers K B Z v := by
  have h (i) (p : i≤ K) : ∃ z,At (axis (Z i)) z B := by
    obtain ⟨J,a,b⟩ := w₀.axis_model p
    exact nearby a (w₀.good i p).pick.1 w₀.nz b w₀.height
  choose! v u using h
  exact ⟨v,u⟩

lemma linked (p : i< K) : Linked 5 L (axis (Z i)) (axis (Z (i+1))) := by
  obtain ⟨F,G,z⟩ := w₀.integral i p.le
  obtain ⟨H,I,y⟩ := w₀.integral (i+1) p
  have b := w₀.good i p.le
  have j := SigmaSmallSteps.step w₀.nz (by rw [b.total];decide) (w₀.step i p) z y b.pick
    (w₀.good (i+1) p).pick
  rwa [b.total] at j

lemma transfer (p : i< K) (a : At (axis (Z i)) z M) :
    At (axis (Z (i+1))) z (B*M+B) := by
  obtain ⟨J,m,_⟩ := w₀.axis_model (show i+1≤ K from p)
  exact transmit w₀.toBound (w₀.linked p) m a

end Chain

#print axioms Chain.axis_model
#print axioms Chain.centers
#print axioms Chain.linked
#print axioms Chain.transfer
end
end SigmaLocalShape

/-! At each center the next two linear values are bounded by B³ and B⁵. The centers move by at most B⁴ per transition. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}
variable {V : ℕ → ℤ}

namespace Chain
variable (w₀ : Chain K B Z L) (vc : Centers K B Z V)
include w₀ vc

lemma next (p : i< K) : At (axis (Z (i+1))) (V i) (B^3) :=
  Small.mono (w₀.transfer p (vc i p.le)) (once w₀.two)

lemma after (p : i+2≤ K) : At (axis (Z (i+2))) (V i) (B^5) :=
  Small.mono (w₀.transfer (i:=i+1) p (w₀.next vc (by omega))) (twice w₀.two (by decide : 1≤3))

lemma increment (p : i< K) : (V i-V (i+1)).natAbs≤ B^4 := by
  obtain ⟨F,k,_⟩ := w₀.axis_model (show i+1≤ K from p)
  exact (distance k (w₀.good _ p).pick.1 (w₀.next vc p) (vc _ p)).trans (gap w₀.two)

theorem spread (u : i≤ j) (l : j≤ K) : (V i-V j).natAbs≤ j*B^4 := by
  induction j,u using Nat.le_induction with
  | base => simp
  | succ j o ih =>
    have x := ih (by omega)
    have y := w₀.increment vc (i:=j) l
    rw [Nat.succ_mul]
    omega

end Chain

#print axioms Chain.next
#print axioms Chain.after
#print axioms Chain.increment
#print axioms Chain.spread
end
end SigmaLocalShape

/-! There are at most B⁵⁹ possible records. The powers leave room to count each integer entry independently. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}
variable {V : ℕ → ℤ}

def grid (B : ℕ) : Finset ℚ :=
  (Icc (-((B^5:ℕ):ℤ)) ((B^5:ℕ):ℤ)).image fun x : ℤ => (x:ℚ)

def lines (B : ℕ) : Finset ℚ[X] :=
  (grid B ×ˢ grid B).image fun y => C y.1*X+C y.2

def table (B : ℕ) : Finset Code :=
  lines B ×ˢ lines B ×ˢ lines B ×ˢ range 3 ×ˢ grid B ×ˢ grid B ×ˢ (univ : Finset Bool)

lemma grid_mem (a : Small (B^5) α) : α∈grid B := by
  obtain ⟨x,rfl,h⟩ := a
  exact mem_image.mpr ⟨x,mem_Icc.mpr (by omega),rfl⟩

lemma line_mem (a : P.natDegree=1) (s : Small (B^5) P.leadingCoeff)
    (x : At P z (B^5)) : move z P∈lines B := by
  have p : (move z P).natDegree=1 := (move_deg _ _).trans a
  have j := affine p.le
  rw [←p,coeff_natDegree,move_lc,coeff_zero_eq_eval_zero,move_eval,zero_add] at j
  exact mem_image.mpr ⟨(P.leadingCoeff,P.eval (z:ℚ)),
    mem_product.mpr ⟨grid_mem s,grid_mem x⟩,j.symm⟩

lemma grid_card (h : 2≤ B) : (grid B).card≤ B^7 := by
  refine card_image_le.trans ?_
  rw [Int.card_Icc,show B^7=B^5*B^2 from pow_add B 5 2]
  have e := Nat.pow_le_pow_left h 2
  have := h.trans (Nat.le_self_pow (by decide : (5:ℕ)≠0) B)
  exact le_trans (b:=B^5*4) (by omega) (Nat.mul_le_mul_left _ e)

lemma lines_card (h : 2≤ B) : (lines B).card≤ B^14 := by
  refine card_image_le.trans ?_
  rw [card_product,show B^14=B^7*B^7 from pow_add B 7 7]
  exact Nat.mul_le_mul (grid_card h) (grid_card h)

theorem table_card (h : 2≤ B) : (table B).card≤ B^59 := by
  simp only [table,card_product,card_range,card_univ,Fintype.card_bool]
  have t : 3≤ B^2 := le_trans (b:=2^2) (by decide) (Nat.pow_le_pow_left h _)
  have s := lines_card h
  have g := grid_card h
  apply (Nat.mul_le_mul s (Nat.mul_le_mul s (Nat.mul_le_mul s
    (Nat.mul_le_mul t (Nat.mul_le_mul g (Nat.mul_le_mul g h)))))).trans
  exact le_of_eq (by ring)

#print axioms grid_mem
#print axioms line_mem
#print axioms grid_card
#print axioms lines_card
#print axioms table_card
end
end SigmaLocalShape

/-! The chart at a center and its next two linear coordinates give an entry of the common table. The same center is used at all three rows. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}
variable {V : ℕ → ℤ}

def entry (Z : ℕ → Frame) (V : ℕ → ℤ) (i : ℕ) :=
  code (shift (V i) (Z i)) (shift (V i) (Z (i+1))) (shift (V i) (Z (i+2)))

namespace Chain
variable (w₀ : Chain K B Z L)
include w₀

lemma lead_small (p : i≤ K) :
    Small (B^5) (Z i).1.leadingCoeff ∧ Small (B^5) (Z i).2.leadingCoeff := by
  obtain ⟨F,G,m⟩ := w₀.integral i p
  have x : F.leadingCoeff∣L := m.product ▸ dvd_mul_of_dvd_right
    (dvd_pow_self _ (by decide : 2≠0)) _
  have y : G.leadingCoeff∣L := m.product ▸ dvd_mul_right _ _
  have b := w₀.height.trans (Nat.le_self_pow (by decide : (5:ℕ)≠0) B)
  exact ⟨⟨_,m.base.lc,(Int.natAbs_le_of_dvd_ne_zero x w₀.nz).trans b⟩,
    ⟨_,m.cofactor.lc,(Int.natAbs_le_of_dvd_ne_zero y w₀.nz).trans b⟩⟩

lemma nearby_line (p : i≤ K) (t : At (axis (Z i)) z (B^5)) :
    axis (shift z (Z i))∈lines B := by
  rw [axis_shift]
  apply line_mem (w₀.good i p).pick.1 _ t
  unfold axis
  split
  · exact (w₀.lead_small p).1
  exact (w₀.lead_small p).2

theorem entry_mem (vc : Centers K B Z V) (p : i+2≤ K) :
    entry Z V i∈table B := by
  have b : 1≤ B := Nat.le_trans (by decide : 1≤2) w₀.two
  have z : i≤ K := by omega
  have x := w₀.nearby_line z (z:=V i) (Small.mono (vc i z) (Nat.le_self_pow (by decide) B))
  have y := w₀.nearby_line (i:=i+1) (by omega) (z:=V i)
    (Small.mono (w₀.next vc (i:=i) (by omega)) (Nat.pow_le_pow_right b (by decide)))
  have t := w₀.nearby_line p (w₀.after vc p)
  obtain ⟨j,l⟩ := w₀.lead_small z
  have h := w₀.good i z
  unfold Good at h
  simp only [entry,code,table,mem_product,mem_range,mem_univ]
  refine ⟨x,y,t,?_,?_,?_,trivial⟩
  · simp only [shift,move_deg];omega
  · simp only [shift,move_lc];exact grid_mem j
  simp only [shift,move_lc];exact grid_mem l

lemma triple (p : i+2≤ K) (y : (Z (i+1)).1.natDegree=1) (z : ℤ) :
    Triple (shift z (Z i)) (shift z (Z (i+1))) (shift z (Z (i+2))) :=
  ⟨(w₀.good i (by omega)).shifted z,(move_deg _ _).trans y,
    (w₀.good _ p).shifted z,translate_step (w₀.step i (by omega)) z,
    translate_step (w₀.step (i+1) p) z⟩

end Chain

#print axioms Chain.lead_small
#print axioms Chain.nearby_line
#print axioms Chain.entry_mem
#print axioms Chain.triple
end
end SigmaLocalShape

/-! Choose one usable triple in each pair of potential starting positions. Two translated records agree, forcing the entire first row to recur after an integer change of input. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}
variable {V : ℕ → ℤ}

lemma space (b : 2≤ B) : 2*B^59+3≤ B^62 := by
  have p := Nat.pow_le_pow_left b 3
  have v := b.trans (Nat.le_self_pow (by decide : (59:ℕ)≠0) B)
  rw [show B^62=B^3*B^59 from pow_add B 3 59]
  exact le_trans (b:=8*B^59) (by omega) (Nat.mul_le_mul_right _ p)

lemma position (w₀ : Chain K B Z L) (l : B^62≤ K) (p : i≤ B^59) :
    ∃ j,2*i≤ j ∧ j≤2*i+1 ∧ j+2≤ B^62 ∧ (Z (j+1)).1.natDegree=1 := by
  have := space w₀.two
  rcases w₀.pair (2*i+1) (by omega) with a|a
  · exact ⟨2*i,by omega,by omega,by omega,a⟩
  exact ⟨2*i+1,by omega,by omega,by omega,a⟩

theorem same_record (w₀ : Chain K B Z L) (l : B^62≤ K) (vc : Centers K B Z V) :
    ∃ i j,i< j ∧ j≤ B^62 ∧ shift (V i) (Z i)=shift (V j) (Z j) := by
  choose! f ax bx cx dx using fun i y => position w₀ l (i:=i) y
  have m : (table B).card<(range (B^59+1)).card := by
    rw [card_range];exact Nat.lt_succ_of_le (table_card w₀.two)
  obtain ⟨x,r,y,s,k,t⟩ := exists_ne_map_eq_of_card_lt_of_maps_to m
    (f:=fun i => entry Z V (f i)) (by
      intro i p
      exact w₀.entry_mem vc ((cx i (Nat.le_of_lt_succ (mem_range.mp p))).trans l))
  have a := Nat.le_of_lt_succ (mem_range.mp r)
  have b := Nat.le_of_lt_succ (mem_range.mp s)
  have g := decode (w₀.triple ((cx x a).trans l) (dx x a) (V (f x)))
    (w₀.triple ((cx y b).trans l) (dx y b) (V (f y))) t
  have x₁ := ax x a
  have x₂ := bx x a
  have y₁ := ax y b
  have y₂ := bx y b
  rcases lt_or_gt_of_ne k with j|j
  · exact ⟨f x,f y,by omega,by have := cx y b;omega,g⟩
  exact ⟨f y,f x,by omega,by have := cx x a;omega,g.symm⟩

#print axioms space
#print axioms position
#print axioms same_record
end
end SigmaLocalShape

/-! A repeated normalized row gives a uniform translation identity for every input. The translation size is bounded independently of the original coefficients. -/

namespace SigmaLocalShape
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaSmallSteps (Pick Linked)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R A C₀ D₀ U W Y : ℚ[X]} {F G J : ℤ[X]}
variable {f g f' g' : Frame} {Z : ℕ → Frame}
variable {L s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {u₀ v₀ : Frame}
variable {V : ℕ → ℤ}

def Return (f g : Frame) (z : ℤ) :=
  ∀ t : ℤ,g.1.eval (t:ℚ)=f.1.eval ((t+z:ℤ):ℚ) ∧
    g.2.eval (t:ℚ)=f.2.eval ((t+z:ℤ):ℚ)

lemma from_shift (e : shift x f=shift y g) : Return f g (x-y) := by
  intro t
  have a := congrArg (fun h : Frame => h.1.eval ((t:ℚ)-y)) e
  have b := congrArg (fun h : Frame => h.2.eval ((t:ℚ)-y)) e
  simp only [shift,move_eval,sub_add_cancel] at a b
  rw [Int.cast_add,Int.cast_sub,show (t:ℚ)+(x-y)=t-y+x by ring]
  exact ⟨a.symm,b.symm⟩

theorem returns (w₀ : Chain K B Z L) (l : B^62≤ K) :
    ∃ i j : ℕ,i< j ∧ j≤ B^62 ∧ ∃ z : ℤ,z.natAbs≤ B^66 ∧ Return (Z i) (Z j) z := by
  obtain ⟨V,m⟩ := w₀.centers
  obtain ⟨i,j,r,s,t⟩ := same_record w₀ l m
  have g := w₀.spread m r.le (s.trans l)
  refine ⟨i,j,r,s,_,?_,from_shift t⟩
  exact g.trans ((Nat.mul_le_mul_right _ s).trans_eq (pow_add B 62 4).symm)

#print axioms from_shift
#print axioms returns
end
end SigmaLocalShape
