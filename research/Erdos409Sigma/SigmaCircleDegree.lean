import Mathlib

/-! The equally spaced points on a positively oriented circle are exact binomial roots. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

def point (r t : ℝ) : ℂ := r * Complex.exp ((t:ℂ)*Complex.I)
def angle (n k : ℕ) : ℝ := k*(2*π)/n

lemma length (h : 0<r) (t : ℝ) : ‖point r t‖ = r := by
  rw [point,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,mul_one,
    Real.norm_eq_abs,abs_of_pos h]

lemma apart (h : 0<r) (t : ℝ) : point r t≠0 :=
  norm_pos_iff.mp (by rw [length h];exact h)

lemma inject (h : 0<r) : Set.InjOn (point r) (Set.Ico 0 (2*π)) := by
  intro x a y b e
  have j : Circle.exp x=Circle.exp y := by
    apply Subtype.ext
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne') e
  exact Circle.exp_injOn_Ico (by simp) a b j

lemma increasing (p : 0<n) : StrictMono (angle n) := by
  intro i j h
  unfold angle
  gcongr

lemma finish (p : 0<n) : angle n n = 2*π := by
  unfold angle
  have b : (n:ℝ)≠0 := by positivity
  field_simp

lemma power (p : 0<n) (r : ℝ) (k : ℕ) :
    point r (angle n k)^n=(r:ℂ)^n := by
  rw [point,mul_pow,←Complex.exp_nat_mul]
  have z : (n:ℂ)*((angle n k:ℂ)*Complex.I)=(k:ℂ)*(2*π*Complex.I) := by
    unfold angle
    push_cast
    have j : (n:ℂ)≠0 := by exact_mod_cast p.ne'
    field_simp
  rw [z,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]

#print axioms point
#print axioms angle
#print axioms length
#print axioms apart
#print axioms inject
#print axioms increasing
#print axioms finish
#print axioms power

end
end SigmaHeliotrope

/-! Interior points of successive arcs remain distinct after passage to the complex plane. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

def Inside (f : Fin n → ℝ) := ∀ i : Fin n,f i ∈ Set.Ioo (angle n i.val) (angle n (i.val+1))

lemma Inside.bounds {f : Fin n → ℝ} (b : Inside f) (i : Fin n) : f i ∈ Set.Ioo 0 (2*π) := by
  have p : 0<n := Nat.zero_lt_of_lt i.isLt
  constructor
  · have j : angle n 0=0 := by simp [angle]
    exact j ▸ ((increasing p).monotone (Nat.zero_le i.val)).trans_lt (b i).1
  exact (b i).2.trans_le (((increasing p).monotone i.isLt).trans_eq (finish p))

lemma Inside.strict {f : Fin n → ℝ} (b : Inside f) : StrictMono f := by
  intro i j e
  exact (b i).2.trans_le (((increasing (Nat.zero_lt_of_lt i.isLt)).monotone
    (show i.val+1≤j.val from e)).trans (b j).1.le)

lemma many {G : ℂ[X]} {f : Fin n → ℝ} (h : 0<r) (b : Inside f) (g : G≠0)
    (e : ∀ i,G.eval (point r (f i))=0) (z : G.eval (point r 0)=0) :
    n<G.natDegree := by
  let u := fun i => point r (f i)
  have a : Function.Injective u := fun i j k => b.strict.injective
    (inject h (Set.Ioo_subset_Ico_self (b.bounds i)) (Set.Ioo_subset_Ico_self (b.bounds j)) k)
  have y : point r 0∉univ.image u := by
    intro v
    obtain ⟨i,_,k⟩ := mem_image.mp v
    have d := inject h (Set.Ioo_subset_Ico_self (b.bounds i)) ⟨le_rfl,by positivity⟩ k
    exact (b.bounds i).1.ne' d
  have k : insert (point r 0) (univ.image u) ⊆ G.roots.toFinset := by
    intro w j
    rw [Multiset.mem_toFinset,mem_roots g]
    rcases mem_insert.mp j with rfl|p
    · exact z
    obtain ⟨i,_,rfl⟩ := mem_image.mp p
    exact e i
  have t := (card_le_card k).trans ((Multiset.toFinset_card_le _).trans (card_roots' G))
  rwa [card_insert_of_notMem y,card_image_of_injective _ a,card_univ,Fintype.card_fin] at t

#print axioms Inside
#print axioms Inside.bounds
#print axioms Inside.strict
#print axioms many

end
end SigmaHeliotrope

/-! Rolle's theorem between consecutive prescribed points gives a strict degree bound. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

theorem count {G : ℂ[X]} {f : ℝ → ℝ} (p : 0<n) (h : 0<r) (g : G≠0)
    (q : Continuous f) (b : ∀ i,f (angle n i)=1)
    (e : ∀ t,deriv f t=0 → G.eval (point r t)=0)
    (z : G.eval (point r 0)=0) : n<G.natDegree := by
  have a (i : Fin n) : ∃ t∈Set.Ioo (angle n i.val) (angle n (i.val+1)),deriv f t=0 :=
    exists_deriv_eq_zero (increasing p (Nat.lt_succ_self _)) q.continuousOn
      ((b _).trans (b _).symm)
  choose s v j using a
  exact many (f:=s) h v g (fun i => e _ (j i)) z

#print axioms count

end
end SigmaHeliotrope

/-! Differentiate a polynomial with real coefficients along an oriented circle. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

def see (z : ℂ) : ℝ[X] →+* ℂ := eval₂RingHom Complex.ofRealHom z

lemma see_X (z : ℂ) : see z X=z := eval₂_X ..

lemma see_C (z : ℂ) (r : ℝ) : see z (C r)=r := eval₂_C ..

lemma see_eval (z : ℂ) (P : ℝ[X]) : see z P=(P.map Complex.ofRealHom).eval z :=
  eval₂_eq_eval_map Complex.ofRealHom

lemma reflection (z : ℂ) (P : ℝ[X]) : conj (see z P)=see (conj z) P := by
  induction P using Polynomial.induction_on' with
  | add P Q s t => rw [map_add,map_add,s,t,map_add]
  | monomial i a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,see_X,see_C,map_mul,map_pow,
      Complex.conj_ofReal,map_mul,map_pow,see_X,see_C]

lemma speed (r t : ℝ) : HasDerivAt (point r) (Complex.I * point r t) t := by
  have a := (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).const_mul (r:ℂ)
  change HasDerivAt (fun s => point r s) _ _
  simpa [point,id,Function.comp_def,mul_assoc,mul_comm,mul_left_comm] using a

lemma rate (r t : ℝ) (P : ℝ[X]) :
    HasDerivAt (fun s => see (point r s) P)
      (Complex.I * point r t * see (point r t) P.derivative) t := by
  simp only [see_eval,←derivative_map]
  rw [mul_comm]
  exact ((P.map Complex.ofRealHom).hasDerivAt _).comp t (speed r t)

#print axioms see
#print axioms see_X
#print axioms see_C
#print axioms see_eval
#print axioms reflection
#print axioms speed
#print axioms rate

end
end SigmaHeliotrope

/-! The squared modulus detects whether the logarithmic derivative is real. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

def graph (r : ℝ) (P : ℝ[X]) (t : ℝ) := ‖see (point r t) P‖^2

lemma smooth (r : ℝ) (P : ℝ[X]) : Continuous (graph r P) :=
  continuous_iff_continuousAt.mpr fun t => (rate r t P).norm_sq.continuousAt

lemma phase (h : deriv (graph r P) t=0) :
    conj (point r t*see (point r t) P.derivative*conj (see (point r t) P))=
      point r t*see (point r t) P.derivative*conj (see (point r t) P) := by
  have e := (rate r t P).norm_sq.deriv.symm.trans h
  rw [Complex.inner,mul_assoc,mul_assoc,Complex.I_mul_re] at e
  rw [Complex.conj_eq_iff_im,mul_assoc]
  linarith

lemma real_ratio {a b p v : ℂ}
    (e : p*b=a*v) (g : p=0 → a=0) (h : conj (v*conj p)=v*conj p) :
    a*conj b=b*conj a := by
  by_cases n : p=0
  · rw [g n,map_zero,zero_mul,mul_zero]
  have j := congrArg (starRingEnd ℂ) e
  rw [map_mul,map_mul] at j
  rw [map_mul,starRingEnd_self_apply] at h
  apply mul_left_cancel₀ (mul_ne_zero n ((map_ne_zero (starRingEnd ℂ)).mpr n))
  calc
    _ = a*p*(conj p*conj b) := by ring
    _ = a*conj a*(conj v*p) := by rw [j];ring
    _ = conj a*conj p*(a*v) := by rw [h];ring
    _ = _ := by rw [←e];ring

#print axioms graph
#print axioms smooth
#print axioms phase
#print axioms real_ratio

end
end SigmaHeliotrope

/-! Even at a zero of the original polynomial, the reduced relation still holds. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

lemma transfer (h : 0<r) (f : P*B=A*X*derivative P) (q : P∣(A*X)^k)
    (g : deriv (graph r P) t=0) :
    see (point r t) A*conj (see (point r t) B)=
      see (point r t) B*conj (see (point r t) A) := by
  apply real_ratio _ _ (phase g)
  · have e := congrArg (see (point r t)) f
    rwa [map_mul,map_mul,map_mul,see_X,mul_assoc] at e
  intro e
  have y := map_dvd (see (point r t)) q
  rw [map_pow,map_mul,see_X,e,zero_dvd_iff] at y
  exact (mul_eq_zero.mp (pow_eq_zero_iff'.mp y).1).resolve_right (apart h _)

lemma start (r : ℝ) (A B : ℝ[X]) :
    see (point r 0) A*conj (see (point r 0) B)=
      see (point r 0) B*conj (see (point r 0) A) := by
  rw [reflection,reflection,show conj (point r 0)=point r 0 by simp [point],mul_comm]

#print axioms transfer
#print axioms start

end
end SigmaHeliotrope

/-! A sign change on the positive real axis rules out a monomial. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

lemma narrow (v : P.natDegree≤P.natTrailingDegree) :
    P=C P.leadingCoeff*X^P.natDegree := by
  rw [C_mul_X_pow_eq_monomial]
  ext i
  by_cases e : P.natDegree=i
  · subst i
    rw [coeff_monomial_same,coeff_natDegree]
  simp only [coeff_monomial,e,↓reduceIte]
  rcases lt_or_gt_of_ne e with k|k
  · exact coeff_eq_zero_of_natDegree_lt k
  exact coeff_eq_zero_of_lt_natTrailingDegree (k.trans_le v)

lemma spread (u : 0<a) (h : 0<r) (p : 0<P.eval a) (b : P.eval r= -1) :
    P.natTrailingDegree<P.natDegree := by
  by_contra! w
  have y := narrow w
  rw [y,eval_mul,eval_C,eval_pow,eval_X] at p b
  have e := pos_of_mul_pos_left p (pow_pos u _).le
  have j := mul_pos e (pow_pos h P.natDegree)
  linarith

#print axioms narrow
#print axioms spread

end
end SigmaHeliotrope

/-! Extract the first possible coefficient from each side of the differential identity. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

lemma initial (P B : ℝ[X]) (j : ℕ) (h : ∀ i<j,P.coeff i=0) :
    (P*B).coeff j=P.coeff j * B.coeff 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (j,0) ?_ ?_
  · rintro ⟨a,b⟩ k l
    have m : a+b=j := mem_antidiagonal.mp k
    have v : a<j := lt_of_le_of_ne (by omega) (by
      intro e
      exact l (Prod.ext e (show b=0 by omega)))
    exact mul_eq_zero_of_left (h _ v) _
  intro e
  exact (e (mem_antidiagonal.mpr (Nat.add_zero j))).elim

lemma weighted (P : ℝ[X]) (i : ℕ) :
    (X*derivative P).coeff i=P.coeff i*(i:ℝ) := by
  cases i with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

lemma first (w : P≠0) (f : P*B=A*X*derivative P) :
    B.coeff 0=(P.natTrailingDegree:ℝ)*A.coeff 0 := by
  let j := P.natTrailingDegree
  have a : ∀ i<j,P.coeff i=0 := fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  have b : ∀ i<j,(X*derivative P).coeff i=0 := by
    intro i k
    rw [weighted,a i k,zero_mul]
  have e := congrArg (fun S : ℝ[X] => S.coeff j) f
  change (P*B).coeff j=(A*X*derivative P).coeff j at e
  rw [mul_assoc,mul_comm A,initial _ _ _ a,initial _ _ _ b,weighted,mul_assoc] at e
  exact mul_left_cancel₀ (trailingCoeff_nonzero_iff_nonzero.mpr w) e

#print axioms initial
#print axioms weighted
#print axioms first

end
end SigmaHeliotrope

/-! The leading slope equals the full degree and differs from the initial slope. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

lemma highest (w : P≠0) (f : P*B=A*X*derivative P) :
    B.leadingCoeff=P.natDegree*A.leadingCoeff := by
  have e := congrArg Polynomial.leadingCoeff f
  simp only [leadingCoeff_mul,leadingCoeff_derivative,leadingCoeff_X] at e
  apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr w)
  rw [e]
  ring

lemma same_degree (a : A≠0) (m : 0<P.natDegree) (f : P*B=A*X*derivative P) :
    B.natDegree=A.natDegree := by
  have h : P≠0 := ne_zero_of_natDegree_gt m
  have t := derivative_ne_zero.mpr m.ne'
  have v := mul_ne_zero a X_ne_zero
  have r : B≠0 := right_ne_zero_of_mul (f ▸ mul_ne_zero v t : P*B≠0)
  have e := congrArg Polynomial.natDegree f
  rw [natDegree_mul h r,natDegree_mul v t,natDegree_mul a X_ne_zero,
    natDegree_derivative,natDegree_X] at e
  omega

lemma distinct (a : A.coeff 0≠0) (m : P.natTrailingDegree<P.natDegree)
    (f : P*B=A*X*derivative P) :
    A.coeff 0 * B.leadingCoeff ≠ B.coeff 0 * A.leadingCoeff := by
  have j : P≠0 := ne_zero_of_natDegree_gt m
  have k : A≠0 := by rintro rfl;exact a (coeff_zero _)
  rw [first j f,highest j f]
  intro e
  apply (show (P.natTrailingDegree:ℝ) ≠ P.natDegree by exact_mod_cast m.ne)
  apply mul_right_cancel₀ a
  apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr k)
  rw [←e]
  ring

#print axioms highest
#print axioms same_degree
#print axioms distinct

end
end SigmaHeliotrope

/-! Compare the logarithmic slope with its reflection in the circle. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

def back (r : ℝ) (P : ℝ[X]) := P.reverse.comp (C ((r^2)⁻¹)*X)

def test (r : ℝ) (A B : ℝ[X]) := A*back r B-B*back r A

lemma back_first (r : ℝ) (A : ℝ[X]) : (back r A).coeff 0=A.leadingCoeff := by
  rw [coeff_zero_eq_eval_zero,back,eval_comp,eval_mul,eval_X,mul_zero,
    ←coeff_zero_eq_eval_zero,coeff_zero_reverse]

lemma back_short (r : ℝ) (A : ℝ[X]) : (back r A).natDegree≤A.natDegree := by
  have w : (C ((r^2)⁻¹)*X).natDegree≤1 := by compute_degree!
  rw [back,natDegree_comp]
  exact (Nat.mul_le_mul A.reverse_natDegree_le w).trans_eq (Nat.mul_one _)

lemma short (r : ℝ) (j : B.natDegree=A.natDegree) : (test r A B).natDegree≤2*A.natDegree := by
  have a := (natDegree_mul_le (p:=A) (q:=back r B)).trans
    (Nat.add_le_add_left (back_short r B) _)
  have b := (natDegree_mul_le (p:=B) (q:=back r A)).trans
    (Nat.add_le_add_left (back_short r A) _)
  rw [j] at a b
  rw [test,two_mul]
  exact (natDegree_sub_le ..).trans (max_le a b)

lemma nonzero (r : ℝ) (a : A.coeff 0≠0) (m : P.natTrailingDegree<P.natDegree)
    (f : P*B=A*X*derivative P) : test r A B≠0 := by
  intro g
  have j := congrArg (fun t : ℝ[X] => t.coeff 0) g
  simp only [test,coeff_sub,mul_coeff_zero,back_first,coeff_zero,sub_eq_zero] at j
  exact distinct a m f j

#print axioms back
#print axioms test
#print axioms back_first
#print axioms back_short
#print axioms short
#print axioms nonzero

end
end SigmaHeliotrope

/-! Complex conjugation on the circle is given by the reciprocal polynomial. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

lemma inverse (h : 0<r) (t : ℝ) :
    (((r^2)⁻¹ : ℝ):ℂ)*point r t=(conj (point r t))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,length h,Complex.ofReal_inv]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ h.ne'))

lemma value (h : 0<r) (t : ℝ) (A : ℝ[X]) :
    see (point r t) (back r A)*conj (point r t)^A.natDegree=conj (see (point r t) A) := by
  let z := point r t
  let _ := invertibleOfNonzero ((map_ne_zero (starRingEnd ℂ)).mpr (apart h t))
  have p := eval₂_reverse_mul_pow Complex.ofRealHom (conj z) A
  rw [invOf_eq_inv] at p
  rw [reflection,back]
  change (A.reverse.comp (C ((r^2)⁻¹)*X)).eval₂ Complex.ofRealHom z * conj z^A.natDegree = _
  rw [eval₂_comp]
  change A.reverse.eval₂ Complex.ofRealHom (see (point r t) (C ((r^2)⁻¹)*X)) *
    conj z^A.natDegree = _
  rw [map_mul,see_X,see_C,inverse h t]
  exact p

#print axioms inverse
#print axioms value

end
end SigmaHeliotrope

/-! Each stationary point is a root of the reflected comparison polynomial. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

lemma zero (h : 0<r) (d : B.natDegree=A.natDegree)
    (g : see (point r t) A*conj (see (point r t) B)=
      see (point r t) B*conj (see (point r t) A)) :
    ((test r A B).map Complex.ofRealHom).eval (point r t)=0 := by
  rw [←see_eval,test,map_sub,map_mul,map_mul,sub_eq_zero]
  apply mul_right_cancel₀ (pow_ne_zero A.natDegree
    ((map_ne_zero (starRingEnd ℂ)).mpr (apart h t)))
  have e := value h t B
  rw [d] at e
  rw [mul_assoc,e,mul_assoc,value h]
  exact g

#print axioms zero

end
end SigmaHeliotrope

/-! The binomial fiber gives the negative value on the real axis and on all the equally spaced points. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

lemma radius (p : 0<n) (h : 0<c) : ∃ r:ℝ,0<r ∧ c*r^n=1 := by
  refine ⟨(c⁻¹)^((n:ℝ)⁻¹),by positivity,?_⟩
  rw [Real.rpow_inv_natCast_pow (inv_nonneg.mpr h.le) p.ne',mul_inv_cancel₀ h.ne']

lemma negative (k : c*r^n=1) (m : C c*X^n-1∣P+1) : P.eval r= -1 := by
  obtain ⟨H,f⟩ := m
  have t := congrArg (Polynomial.eval r) f
  rwa [eval_add,eval_one,eval_mul,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X,
    k,sub_self,zero_mul,add_eq_zero_iff_eq_neg] at t

lemma unit (p : 0<n) (k : c*r^n=1) (m : C c*X^n-1∣P+1) (i : ℕ) :
    graph r P (angle n i)=1 := by
  obtain ⟨H,f⟩ := m
  have t := congrArg (see (point r (angle n i))) f
  have b : (c:ℂ)*(r:ℂ)^n=1 := by exact_mod_cast k
  rw [map_add,map_one,map_mul,map_sub,map_mul,see_C,map_pow,see_X,power p,b,
    map_one,sub_self,zero_mul,add_eq_zero_iff_eq_neg] at t
  rw [graph,t,norm_neg,norm_one,one_pow]

#print axioms radius
#print axioms negative
#print axioms unit

end
end SigmaHeliotrope

/-! The nonzero roots of a polynomial with the prescribed sign and fiber must cover more than half the degree of the binomial. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical ComplexConjugate Real
open Polynomial Finset
variable {r t s c a : ℝ} {z : ℂ} {k i j n d : ℕ}
variable {A B P Q : ℝ[X]}

theorem bound_real (p : 0<n) (b : 0<c) (u : 0<a)
    (m : C c*X^n-1∣P+1) (g : 0<P.eval a) (o : A.coeff 0≠0)
    (j : P∣A*X*derivative P) (v : P∣(A*X)^k) : n<2*A.natDegree := by
  obtain ⟨r,h,x⟩ := radius p b
  obtain ⟨B,e⟩ := j
  have f := e.symm
  have s := spread u h g (negative x m)
  have t : A≠0 := by rintro rfl;exact o (coeff_zero _)
  have d := same_degree t (Nat.zero_lt_of_lt s) f
  have z : (test r A B).map Complex.ofRealHom≠0 :=
    Polynomial.map_ne_zero (nonzero r o s f)
  have w := count p h z (smooth r P) (unit p x m)
    (fun _ y => zero h d (transfer h f v y)) (zero h d (start r A B))
  exact w.trans_le (natDegree_map_le.trans (short r d))

#print axioms bound_real

end
end SigmaHeliotrope

/-! Package the fiber equation, the logarithmic derivative, and the support of the roots. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical
open Polynomial Finset
variable {K L : Type} [CommRing K] [CommRing L] {k n : ℕ}
variable {c : K} {P A H J R : K[X]}

structure Laws (n k : ℕ) (c : K) (P A H J R : K[X]) : Prop where
  fiber : P+1=(C c*X^n-1)*H
  differential : A*X*derivative P=P*J
  roots : (A*X)^k=P*R

lemma Laws.map (g : Laws n k c P A H J R) (f : K →+* L) :
    Laws n k (f c) (P.map f) (A.map f) (H.map f) (J.map f) (R.map f) := by
  constructor
  · simpa only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,
      map_X,map_C,Polynomial.map_one] using congrArg (Polynomial.map f) g.fiber
  · simpa only [Polynomial.map_mul,map_X,derivative_map] using
      congrArg (Polynomial.map f) g.differential
  · simpa only [Polynomial.map_mul,map_X,Polynomial.map_pow] using
      congrArg (Polynomial.map f) g.roots

#print axioms Laws.mk
#print axioms Laws.map

end
end SigmaHeliotrope

/-! An exact rational specialization allows the real inequality to be used without changing any degree. -/

namespace SigmaHeliotrope
noncomputable section
open scoped Classical
open Polynomial Finset
variable {k n v w y : ℕ}
variable {P A H J R : ℚ[X]}

theorem bound_rat (p : 0<n) (b : 0<v) (u : 0<w) (z : 0<y)
    (g : Laws n k (v:ℚ) P A H J R) (o : A.coeff 0≠0) (h : P.eval (w:ℚ)=y) :
    n < 2*A.natDegree := by
  let f := algebraMap ℚ ℝ
  have j := g.map f
  have a : 0<f (v:ℚ) := by simp [f];exact b
  have t : 0<f (w:ℚ) := by simp [f];exact u
  have s : 0<(P.map f).eval (f (w:ℚ)) := by
    rw [eval_map,eval₂_at_apply,h]
    simp [f];exact z
  have r : (A.map f).coeff 0≠0 := by
    rw [coeff_map]
    exact (_root_.map_ne_zero f).mpr o
  exact (bound_real p a t ⟨_,j.fiber⟩ s r ⟨_,j.differential⟩ ⟨_,j.roots⟩).trans_le
    (Nat.mul_le_mul_left _ natDegree_map_le)

#print axioms bound_rat

end
end SigmaHeliotrope
