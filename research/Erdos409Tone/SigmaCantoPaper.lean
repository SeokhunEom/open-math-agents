import SigmaMastPaper

/-! A pair of decompositions gives a linear numerator over a monic quadratic. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L

def W (f : K) : K[X] := X^2-C f
def N (c d : K) : K[X] := C c*X+C d

lemma degreeW (f : K) : (W f).natDegree=2 := by
  have s : (C f).natDegree < (X^2 : K[X]).natDegree := by simp
  rw [W,natDegree_sub_eq_left_of_natDegree_lt s]
  simp

lemma degreeN (c d : K) : (N c d).natDegree≤1 := by
  unfold N
  compute_degree!

lemma pencil (h : d^2≠c^2*f) : IsCoprime (W f) (N c d) := by
  have g : d^2-c^2*f≠0 := sub_ne_zero.mpr h
  refine ⟨C ((d^2-c^2*f)⁻¹) * C c^2,C ((d^2-c^2*f)⁻¹) * (C d-C c*X),?_⟩
  calc
    _ = C ((d^2-c^2*f)⁻¹) * C (d^2-c^2*f) := by
      simp only [N,W,map_sub,map_pow,map_mul]
      ring
    _ = 1 := by rw [←map_mul,inv_mul_cancel₀ g,map_one]

lemma flat (h : W f ∣ N c d) : c=0 ∧ d=0 := by
  have e := eq_zero_of_dvd_of_natDegree_lt h
    (by rw [degreeW]; exact (degreeN _ _).trans_lt (by decide))
  have u := congrArg (fun p : K[X] => p.coeff 1) e
  have v := congrArg (fun p : K[X] => p.coeff 0) e
  simp [N,coeff_C] at u v
  exact ⟨u,v⟩

end
end SigmaCanto

/-! The homogeneous transition and its first derivative at an arbitrary vector. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}

def form {R : Type} [CommRing R] (a q o : R) : R :=
  (a+o)*(q^2+q*o+o^2)-o^3

def slope {R : Type} [CommRing R] (a q o h l m : R) : R :=
  (h+m)*(q^2+q*o+o^2)+(a+o)*(2*q*l+q*m+l*o+2*o*m)-3*o^2*m

def value (w : K × K × K) := form w.1 w.2.1 w.2.2

def grad (w u : K × K × K) := slope w.1 w.2.1 w.2.2 u.1 u.2.1 u.2.2

lemma euler (w : K × K × K) : grad w w=3*value w := by
  unfold grad value form slope
  ring

lemma expand {R : Type} [CommRing R] (a q o h l m U V : R) :
    form (h*U+a*V) (l*U+q*V) (m*U+o*V)=
      form a q o*V^3+slope a q o h l m*U*V^2+
        slope h l m a q o*V*U^2+form h l m*U^3 := by
  unfold form slope
  ring

lemma lift_form (a q o : K) (h l m U V : L) :
    form (h*U+ι a*V) (l*U+ι q*V) (m*U+ι o*V)=
      ι (form a q o)*V^3+slope (ι a) (ι q) (ι o) h l m*U*V^2+
        slope h l m (ι a) (ι q) (ι o)*V*U^2+form h l m*U^3 := by
  rw [expand]
  simp only [form,map_sub,map_mul,map_add,map_pow]

end
end SigmaCanto

/-! A second-order divisibility extracts the constant and the two first derivatives. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}

lemma peel (h : d^2≠c^2*f) (p : W f ^ 2 ∣
    C i*N c d^3+N j k*W f*N c d^2) : i=0 ∧ j=0 ∧ k=0 := by
  have t := pencil h
  have a : W f ∣ C i*N c d^3 := by
    have l := (dvd_pow_self (W f) (by decide : (2:ℕ)≠0)).trans p
    exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left (W f) (N j k)) (N c d^2))).mp l
  have b : i=0 := C_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt
    (t.pow_right.dvd_of_dvd_mul_right a) (by simp [degreeW]))
  have z : W f≠0 := fun e => by simpa [e] using degreeW f
  rw [b,map_zero,zero_mul,zero_add,sq,mul_comm (N j k),mul_assoc] at p
  exact ⟨b,flat (t.pow_right.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left z).mp p))⟩

def ray (f c d u v w : K) := N u v*W f+C w*N c d

lemma slopeN (u v w : K × K × K) :
    slope (C w.1) (C w.2.1) (C w.2.2)
      (N u.1 v.1) (N u.2.1 v.2.1) (N u.2.2 v.2.2)=N (grad w u) (grad w v) := by
  simp only [grad,slope,N,map_sub,map_add,map_mul,map_pow,map_ofNat]
  ring

end
end SigmaCanto

/-! A point of multiplicity at least two on the homogeneous transition. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}

theorem singular (h : d^2≠c^2*f)
    (e : W f^2 ∣ form (ray f c d u.1 v.1 w.1) (ray f c d u.2.1 v.2.1 w.2.1)
      (ray f c d u.2.2 v.2.2 w.2.2)) :
    value w=0 ∧ grad w u=0 ∧ grad w v=0 := by
  have m : form (C w.1) (C w.2.1) (C w.2.2) = C (value w) := by
    simp only [value,form,map_add,map_sub,map_mul,map_pow]
  rw [ray,ray,ray,expand,slopeN,m] at e
  apply peel h
  apply (dvd_add_left _).mp ((dvd_add_left _).mp e)
  · exact dvd_mul_left _ _
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide : (2:ℕ)≤3)) _

end
end SigmaCanto

/-! Homogenize at the ratio of the two possible square factors. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}

def mix (i j k : K) (x z y : L) := ι i*x+ι j*z+ι k*y

lemma ae_ray (g : z≠0) (e : y*x^2=mix c d f x z y*z^2) (i j k : K) :
    aeval (x/z) (ray f c d i j k)=mix i j k x z y * (aeval (x/z) (W f)/z) := by
  simp only [aeval_C,aeval_X,ray,N,W,map_sub,map_pow,map_add,map_mul,mix] at e ⊢
  field_simp
  linear_combination -ι k * e

lemma ray_identity (g : z≠0) (e : y*x^2=mix c d f x z y*z^2)
    (h : Transcendental K (x/z))
    (a : form (mix u.1 v.1 w.1 x z y) (mix u.2.1 v.2.1 w.2.1 x z y)
      (mix u.2.2 v.2.2 w.2.2 x z y)=y*x^2) :
    form (ray f c d u.1 v.1 w.1) (ray f c d u.2.1 v.2.1 w.2.1)
      (ray f c d u.2.2 v.2.2 w.2.2) = W f^2*(N c d*X^2) := by
  apply transcendental_iff_injective.mp h
  have h₀ := ae_ray g e 0 0 1
  simp only [ray,N,map_zero,zero_mul,zero_add,map_one,one_mul,mix] at h₀
  change aeval (x/z) (N c d)=y*(aeval (x/z) (W f)/z) at h₀
  have hh (p q r : K[X]) : aeval (x/z) (form p q r)=
      form (aeval (x/z) p) (aeval (x/z) q) (aeval (x/z) r) := by
    simp only [form,map_sub,map_add,map_mul,map_pow]
  rw [hh,ae_ray g e,ae_ray g e,ae_ray g e,map_mul,map_pow,map_mul,h₀,map_pow,aeval_X]
  have j (a q o p : L) : form (a*p) (q*p) (o*p)=form a q o*p^3 := by
    unfold form
    ring
  rw [j,a]
  ring

lemma ratio (g : z≠0) (e : y*x^2=mix c d f x z y*z^2)
    (h : Transcendental K (x/z))
    (a : form (mix u.1 v.1 w.1 x z y) (mix u.2.1 v.2.1 w.2.1 x z y)
      (mix u.2.2 v.2.2 w.2.2 x z y)=y*x^2) :
    W f^2 ∣ form (ray f c d u.1 v.1 w.1) (ray f c d u.2.1 v.2.1 w.2.1)
      (ray f c d u.2.2 v.2.2 w.2.2) :=
  ⟨_,ray_identity g e h a⟩

end
end SigmaCanto

/-! At a free input the derivative in the cofactor direction must vanish. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}

def Free (K : Type) [Field K] [Algebra K L] (a q : L) : Prop :=
  ∀ i j k : K,mix i j k a q 1=0 → i=0 ∧ j=0 ∧ k=0

def polar (w : K × K × K) : K × K × K :=
  (slope w.1 w.2.1 w.2.2 1 0 0,slope w.1 w.2.1 w.2.2 0 1 0,
   slope w.1 w.2.1 w.2.2 0 0 1)

lemma grad_polar (w u : K × K × K) :
    grad w u=(polar w).1*u.1+(polar w).2.1*u.2.1+(polar w).2.2*u.2.2 := by
  unfold grad polar
  simp only [slope]
  ring

lemma pair_polar (u v w : K × K × K) (x z y : L) :
    mix (polar w).1 (polar w).2.1 (polar w).2.2
      (mix u.1 v.1 w.1 x z y) (mix u.2.1 v.2.1 w.2.1 x z y)
      (mix u.2.2 v.2.2 w.2.2 x z y) =
      mix (grad w u) (grad w v) (grad w w) x z y := by
  simp only [mix,grad_polar,map_add,map_mul]
  ring

lemma vanish [LinearOrder K] [IsStrictOrderedRing K]
    (p : Free K a q) (e₁ : mix u.1 v.1 w.1 x z y=a)
    (e₂ : mix u.2.1 v.2.1 w.2.1 x z y=q)
    (e₃ : mix u.2.2 v.2.2 w.2.2 x z y=1)
    (h : value w=0 ∧ grad w u=0 ∧ grad w v=0) : w.2.1=0 ∧ w.2.2=0 := by
  have g := pair_polar u v w x z y
  rw [e₁,e₂,e₃,euler,h.1,h.2.1,h.2.2,mul_zero,
    show mix (0:K) 0 0 x z y=0 by simp [mix]] at g
  have r := (p _ _ _ g).1
  simp only [polar,slope] at r
  constructor <;> nlinarith [sq_nonneg (w.2.1+w.2.2),sq_nonneg w.2.2,sq_nonneg w.2.1]

end
end SigmaCanto

/-! A rational cubic equipped with its distinguished nonconstant parameter. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

structure Node (c d f : K) (x z y : L) : Prop where
  nz : z≠0
  ratio : Transcendental K (x/z)
  eqn : y*x^2=mix c d f x z y*z^2
  sep : d^2≠c^2*f

def Loose (K : Type) [Field K] [Algebra K L] (x z y : L) : Prop :=
  ∀ i j k : K,mix i j k x z y=0 → i=0 ∧ j=0 ∧ k=0

lemma Node.loose (o : Node c d f x z y) : Loose K x z y := by
  intro i j k r
  have t : ray f c d i j k=0 :=
    transcendental_iff_injective.mp o.ratio (by rw [ae_ray o.nz o.eqn,r,zero_mul,map_zero])
  have b : W f ∣ C k*N c d := ⟨-N i j,by
    rw [ray] at t
    linear_combination t⟩
  have a : k=0 := C_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt
    ((pencil o.sep).dvd_of_dvd_mul_right b) (by simp [degreeW]))
  have z₀ : W f≠0 := fun h => by simpa [h] using degreeW f
  rw [ray,a,map_zero,zero_mul,add_zero] at t
  obtain ⟨e,j'⟩ := flat (f:=f) (c:=i) (d:=j)
    (by rw [(mul_eq_zero.mp t).resolve_right z₀]; exact dvd_zero _)
  exact ⟨e,j',a⟩

lemma Loose.first (o : Loose K x z y) : x≠0 := by
  intro e
  simpa using (o 1 0 0 (by simp [mix,e])).1

lemma Loose.middle (o : Loose K x z y) : z≠0 := by
  intro e
  simpa using (o 0 1 0 (by simp [mix,e])).2.1

end
end SigmaCanto

/-! The tangent cone of a genuine transition cannot be a doubled line. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

lemma depolarize {i j k l m n t : K}
    (e : form (ray f c d i j k) (ray f c d l m 0) (ray f c d n t 0)=
      W f^2*(N c d*X^2)) :
    (ray f c d i j k+N n t*W f)*(N l m^2+N l m*N n t+N n t^2)-
      N n t^3*W f=N c d*X^2 := by
  have z : W f≠0 := fun e => by simpa [e] using degreeW f
  apply mul_left_cancel₀ (pow_ne_zero 2 z)
  rw [←e,form]
  simp only [ray,map_zero,zero_mul,add_zero]
  ring

lemma cusp [LinearOrder K] [IsStrictOrderedRing K]
    (o : Node c d f x z y)
    (a : form (mix i j k x z y) (mix l m 0 x z y) (mix n t 0 x z y)=y*x^2)
    (r : k≠0) : f≠0 ∨ m=0 ∧ t=0 := by
  by_cases z₀ : f=0
  · subst f
    have e := depolarize (ray_identity (u:=(i,l,n)) (v:=(j,m,t)) (w:=(k,0,0)) o.nz o.eqn o.ratio a)
    have e' := congrArg (eval (0:K)) e
    have b : d≠0 := by
      intro u
      exact o.sep (by simp [u])
    simp [W,ray,N,b,r] at e'
    right
    constructor <;> nlinarith [sq_nonneg (m+t),sq_nonneg m,sq_nonneg t]
  exact Or.inl z₀

end
end SigmaCanto

/-! The line at infinity through the double point gives a common normalization. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

lemma Free.vertical (o : Free K a q) (h : ι i*q+ι j=0) : i=0 ∧ j=0 :=
  (o 0 i j (by simpa [mix] using h)).2

lemma Free.twist (o : Free K a q) (p : mix i j k x z y=a)
    (r : mix l m 0 x z y=q) (s : mix n t 0 x z y=1) :
    k≠0 ∧ ¬(m=0 ∧ t=0) := by
  simp only [mix,map_zero,zero_mul,add_zero] at p r s
  have f : ¬(m=0 ∧ t=0) := by
    rintro ⟨rfl,rfl⟩
    rw [map_zero,zero_mul,add_zero] at r s
    have h : ι n*q+ι (-l)=0 := by
      rw [←r,map_neg]
      linear_combination ι l*s
    have a₀ := (o.vertical h).1
    simp [a₀] at s
  refine ⟨?_,f⟩
  intro e
  rw [e,map_zero,zero_mul,add_zero] at p
  have b : l*t-m*n≠0 := by
    intro b₀
    have u : ι t*q+ι (-m)=0 := by
      have u := congrArg (algebraMap K L) b₀
      simp only [map_sub,map_mul,map_zero] at u
      rw [←r,map_neg]
      linear_combination x*u+ι m*s
    have z := o.vertical u
    exact f ⟨neg_eq_zero.mp z.2,z.1⟩
  have g : mix (l*t-m*n) (j*n-i*t) (i*m-j*l) a q 1=0 := by
    rw [←p,←r,←s]
    simp only [mix,map_sub,map_mul]
    ring
  exact b (o _ _ _ g).1

theorem vertex [LinearOrder K] [IsStrictOrderedRing K]
    (o : Node c d f x z y) (v₀ : Free K a q)
    (e₁ : mix u.1 v.1 w.1 x z y=a)
    (e₂ : mix u.2.1 v.2.1 w.2.1 x z y=q)
    (e₃ : mix u.2.2 v.2.2 w.2.2 x z y=1)
    (h : form a q 1=y*x^2) : f≠0 ∧ ι u.2.2*x+ι v.2.2*z=1 := by
  have s := singular o.sep (ratio (u:=u) (v:=v) (w:=w) o.nz o.eqn o.ratio
    (by rw [e₁,e₂,e₃,h]))
  obtain ⟨g,l'⟩ := vanish (u:=u) (v:=v) (w:=w) v₀ e₁ e₂ e₃ s
  rw [g] at e₂
  rw [l'] at e₃
  have p := v₀.twist e₁ e₂ e₃
  refine ⟨(cusp o (i:=u.1) (j:=v.1) (k:=w.1) (l:=u.2.1) (m:=v.2.1)
    (n:=u.2.2) (t:=v.2.2) (by rw [e₁,e₂,e₃,h]) p.1).resolve_right p.2,?_⟩
  simpa only [mix,map_zero,zero_mul,add_zero] using e₃

end
end SigmaCanto

/-! The cubic of the decompositions and its linearization. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

def cone {R : Type} [CommRing R] (c d f x z y : R) :=
  y*x^2-(c*x+d*z+f*y)*z^2

def diff {R : Type} [CommRing R] (c d f x z y i j k : R) :=
  k*x^2+2*y*x*i-(c*i+d*j+f*k)*z^2-2*(c*x+d*z+f*y)*z*j

def atNode (c d f : K) (w : K × K × K) :=
  cone c d f w.1 w.2.1 w.2.2

def atDir (c d f : K) (w u : K × K × K) :=
  diff c d f w.1 w.2.1 w.2.2 u.1 u.2.1 u.2.2

lemma cone_exp {R : Type} [CommRing R] (c d f x z y i j k U V : R) :
    cone c d f (i*U+x*V) (j*U+z*V) (k*U+y*V)=
      cone c d f x z y*V^3+diff c d f x z y i j k*U*V^2+
        diff c d f i j k x z y*V*U^2+cone c d f i j k*U^3 := by
  unfold cone diff
  ring

lemma coneN (c d f : K) (u v w : K × K × K) :
    diff (C c) (C d) (C f) (C w.1) (C w.2.1) (C w.2.2)
      (N u.1 v.1) (N u.2.1 v.2.1) (N u.2.2 v.2.2)=
      N (atDir c d f w u) (atDir c d f w v) := by
  simp only [atDir,diff,N,map_sub,map_add,map_mul,map_pow,map_ofNat]
  ring

end
end SigmaCanto

/-! Affine changes between two points on the cubic preserve the singular direction. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

lemma Node.transfer (o : Node c d f x z y)
    (p : Node c d f (mix u.1 v.1 w.1 x z y) (mix u.2.1 v.2.1 w.2.1 x z y)
      (mix u.2.2 v.2.2 w.2.2 x z y)) :
    cone (C c) (C d) (C f) (ray f c d u.1 v.1 w.1) (ray f c d u.2.1 v.2.1 w.2.1)
      (ray f c d u.2.2 v.2.2 w.2.2)=0 := by
  apply transcendental_iff_injective.mp o.ratio
  simp only [cone,map_sub,map_add,map_mul,map_pow,aeval_C,ae_ray o.nz o.eqn,map_zero]
  have s := p.eqn
  conv at s => rhs; lhs; rw [mix]
  linear_combination (aeval (x/z) (W f)/z)^3 * s

lemma cone_peel (h : d^2≠c^2*f)
    (e : cone (C c) (C d) (C f) (ray f c d u.1 v.1 w.1) (ray f c d u.2.1 v.2.1 w.2.1)
      (ray f c d u.2.2 v.2.2 w.2.2)=0) :
    atNode c d f w=0 ∧ atDir c d f w u=0 ∧ atDir c d f w v=0 := by
  have m : cone (C c) (C d) (C f) (C w.1) (C w.2.1) (C w.2.2) =
      C (atNode c d f w) := by
    simp only [atNode,cone,map_add,map_sub,map_mul,map_pow]
  rw [ray,ray,ray,cone_exp,coneN,m] at e
  have b := dvd_zero (W f^2)
  rw [←e] at b
  apply peel h
  apply (dvd_add_left _).mp ((dvd_add_left _).mp b)
  · exact dvd_mul_left _ _
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide : (2:ℕ)≤3)) _

end
end SigmaCanto

/-! The two new square factors are combinations of the two original ones. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

lemma Node.direction (o : Node c d f x z y)
    (p : Node c d f (mix u.1 v.1 w.1 x z y) (mix u.2.1 v.2.1 w.2.1 x z y)
      (mix u.2.2 v.2.2 w.2.2 x z y)) : w.1=0 ∧ w.2.1=0 := by
  obtain ⟨n₁,n₂,n₃⟩ := cone_peel (u:=u) (v:=v) (w:=w) o.sep
    (o.transfer (u:=u) (v:=v) (w:=w) p)
  have n₄ : atDir c d f w w=0 := by
    unfold atDir diff
    unfold atNode cone at n₁
    linear_combination 3*n₁
  let r := diff c d f w.1 w.2.1 w.2.2
  have a : mix (r 1 0 0) (r 0 1 0) (r 0 0 1)
      (mix u.1 v.1 w.1 x z y) (mix u.2.1 v.2.1 w.2.1 x z y)
      (mix u.2.2 v.2.2 w.2.2 x z y)=0 := by
    calc
      _ = mix (atDir c d f w u) (atDir c d f w v) (atDir c d f w w) x z y := by
        simp only [r,mix,atDir,diff,map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,map_zero]
        ring
      _ = 0 := by simp [n₂,n₃,n₄,mix]
  have s : w.1^2=f*w.2.1^2 := by
    have b := (p.loose _ _ _ a).2.2
    simp [r,diff] at b
    linear_combination b
  have r₀ : w.2.1=0 := by
    by_contra k₀
    have a₀ : c*w.1+d*w.2.1=0 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 k₀)
      unfold atNode cone at n₁
      linear_combination -n₁+w.2.2*s
    apply o.sep
    apply mul_right_cancel₀ (pow_ne_zero 2 k₀)
    linear_combination (d*w.2.1-c*w.1)*a₀+c^2*s
  exact ⟨by simpa [r₀] using s,r₀⟩

end
end SigmaCanto

/-! An independent image forces a nonsingular change of the two factors. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

lemma det (p : Loose K (mix i j 0 x z y) (mix l m 0 x z y) (mix s t k x z y)) :
    i*m-j*l≠0 ∧ k≠0 := by
  have a : i*m-j*l≠0 := by
    intro r
    have b := congrArg (algebraMap K L) r
    simp only [map_sub,map_mul,map_zero] at b
    have h : m=0 := (p m (-j) 0 (by
      simp only [mix,map_neg,map_zero]
      linear_combination x*b)).1
    have h' : l=0 := (p l (-i) 0 (by
      simp only [mix,map_neg,map_zero]
      linear_combination -z*b)).1
    exact p.middle (by simp [mix,h,h'])
  refine ⟨a,fun e => a ?_⟩
  exact (p (t*l-s*m) (s*j-t*i) (i*m-j*l) (by
    simp only [mix,e,map_zero,map_sub,map_mul]
    ring)).2.2

lemma Node.tangent (o : Node c d f x z y)
    (p : Node c d f (mix i j 0 x z y) (mix l m 0 x z y) (mix s t k x z y)) :
    ray f c d s t k*(N i j^2-C f*N l m^2)=
      W f*(C c*N i j+C d*N l m)*N l m^2 := by
  have u := o.transfer (u:=(i,l,s)) (v:=(j,m,t)) (w:=(0,0,k)) p
  have z₀ : W f≠0 := fun b => by simpa [b] using degreeW f
  apply mul_left_cancel₀ (pow_ne_zero 2 z₀)
  simp only [ray,map_zero,zero_mul,add_zero,cone] at u ⊢
  linear_combination u

end
end SigmaCanto

/-! The substitution preserves the tangent cone up to a scalar. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

lemma Node.divide (o : Node c d f x z y)
    (p : Node c d f (mix i j 0 x z y) (mix l m 0 x z y) (mix s t k x z y)) : W f ∣ N i j^2-C f*N l m^2 := by
  have u := o.tangent p
  let Q := N i j^2-C f*N l m^2
  have k₀ := (det p.loose).2
  apply (pencil o.sep).dvd_of_dvd_mul_left
  refine ⟨C k⁻¹*((C c*N i j+C d*N l m)*N l m^2 - N s t*Q),?_⟩
  have e : C k⁻¹*C k=(1:K[X]) := by rw [←map_mul,inv_mul_cancel₀ k₀,map_one]
  unfold ray at u
  change _*Q=_ at u
  change N c d*Q=_
  linear_combination C k⁻¹*u-N c d*Q*e

lemma poly_axes (f i j l m : K) :
    N i j^2-C f*N l m^2 =
    C (i^2-f*l^2)*W f+N (2*(i*j-f*l*m)) (j^2-f*m^2+f*(i^2-f*l^2)) := by
  simp only [N,W,map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

lemma Node.axes [CharZero K] (o : Node c d f x z y)
    (p : Node c d f (mix i j 0 x z y) (mix l m 0 x z y) (mix s t k x z y)) :
    i*j=f*l*m ∧ j^2-f*m^2+f*(i^2-f*l^2)=0 := by
  have a := o.divide p
  rw [poly_axes] at a
  have h := flat ((dvd_add_right (dvd_mul_left _ _)).mp a)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h.1).resolve_left (by norm_num)),h.2⟩

end
end SigmaCanto

/-! Every possible change has one of two orientations. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

lemma signs (a : i*j=f*l*m) (b : j^2-f*m^2+f*(i^2-f*l^2)=0)
    (p : f≠0) (t₀ : i*m-j*l≠0) :
    (j=f*l ∧ m=i) ∨ (j= -(f*l) ∧ m= -i) := by
  have u : j*(i*m-j*l)=f*l*(i^2-f*l^2) := by linear_combination m*a-l*b
  have v : m*(i*m-j*l)=i*(i^2-f*l^2) := by
    apply mul_left_cancel₀ p
    linear_combination j*a-i*b
  have d : (i*m-j*l)^2=(i^2-f*l^2)^2 := by linear_combination i*v-l*u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp d with s|s
  · left
    rw [←s] at u v
    exact ⟨mul_right_cancel₀ t₀ u,mul_right_cancel₀ t₀ v⟩
  right
  constructor <;> apply mul_right_cancel₀ t₀
  · linear_combination u+f*l*s
  linear_combination v+i*s

lemma Node.signs [CharZero K] (o : Node c d f x z y)
    (p : Node c d f (mix i j 0 x z y) (mix l m 0 x z y) (mix s t k x z y)) (r : f≠0) :
    (j=f*l ∧ m=i) ∨ (j= -(f*l) ∧ m= -i) :=
  SigmaCanto.signs (o.axes p).1 (o.axes p).2 r (det p.loose).1

end
end SigmaCanto

/-! For the positive orientation the multiplier cubed is constant on both branches. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}

lemma Node.cycle (o : Node c d f x z y)
    (p : Node c d f (mix i (f*l) 0 x z y) (mix l i 0 x z y) (mix s t k x z y)) :
    W f ∣ N l i^3-C (k*(i^2-f*l^2)) := by
  have e := o.tangent p
  have h : N i (f*l)^2-C f*N l i^2=C (i^2-f*l^2)*W f := by
    simp only [N,W,map_mul,map_sub,map_pow]
    ring
  have m : C c*N i (f*l)+C d*N l i=N c d*N l i-C (c*l)*W f := by
    simp only [N,W,map_mul]
    ring
  have z₀ : W f≠0 := fun e => by simpa [e] using degreeW f
  rw [h,m,ray] at e
  apply (pencil o.sep).dvd_of_dvd_mul_left
  refine ⟨C (c*l)*N l i^2+N s t*C (i^2-f*l^2),?_⟩
  apply mul_left_cancel₀ z₀
  rw [map_mul C k]
  linear_combination -e

lemma Node.multiplier (o : Node c d f x z y)
    (p : Node c d f (mix i (f*l) 0 x z y) (mix l i 0 x z y) (mix s t k x z y)) : l*(3*i^2+f*l^2)=0 := by
  have b : W f ∣ N (l*(3*i^2+f*l^2)) (i^3+3*i*l^2*f-k*(i^2-f*l^2)) := by
    obtain ⟨P,e⟩ := o.cycle p
    refine ⟨P-(C l^3*X+C (3*i*l^2)),?_⟩
    simp only [N,W,map_sub,map_mul,map_add,map_pow,map_ofNat] at e ⊢
    linear_combination e
  exact (flat b).1

end
end SigmaCanto

/-! Fixing a nonzero linear form leaves no motion in the positive orientation over an ordered field. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}

lemma normal (p : Loose K x z y)
    (a : ι α*x+ι β*z=1)
    (b : ι α*mix i j 0 x z y+ι β*mix l m 0 x z y=1) :
    α*i+β*l=α ∧ α*j+β*m=β := by
  have h := p (α*i+β*l-α) (α*j+β*m-β) 0 (by
    simp only [mix,map_add,map_sub,map_mul,map_zero] at b ⊢
    linear_combination b-a)
  exact ⟨sub_eq_zero.mp h.1,sub_eq_zero.mp h.2.1⟩

lemma norm_ne (a : ι α*x+ι β*z=1) : α≠0 ∨ β≠0 := by
  by_contra! h
  simp [h.1,h.2] at a

lemma fixed [LinearOrder K] [IsStrictOrderedRing K]
    (n₁ : α*i+β*l=α) (n₂ : α*(f*l)+β*i=β)
    (p : α≠0 ∨ β≠0) (g : l*(3*i^2+f*l^2)=0) : i=1 ∧ l=0 := by
  have u : (i-1)^2=f*l^2 := by
    rcases p with t|t
    · apply mul_left_cancel₀ t
      linear_combination (i-1)*n₁-l*n₂
    apply mul_left_cancel₀ t
    linear_combination (i-1)*n₂-(f*l)*n₁
  have w : 0<3*i^2+f*l^2 := by nlinarith [sq_nonneg (4*i-1)]
  have v := (mul_eq_zero.mp g).resolve_right w.ne'
  rw [v] at u
  exact ⟨by nlinarith,v⟩

end
end SigmaCanto

/-! In the reverse orientation the invariant linear form determines the entire transformation. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}

def leftMirror (f α β : K) := (f*α^2+β^2)/(f*α^2-β^2)
def sideMirror (f α β : K) := -(2*α*β)/(f*α^2-β^2)

lemma mirror [CharZero K] (n₁ : α*i+β*l=α) (n₂ : α*(-(f*l))+β*(-i)=β)
    (p : α≠0 ∨ β≠0) (q₀ : f≠0) : i=leftMirror f α β ∧ l=sideMirror f α β := by
  have a : i*(f*α^2-β^2)=f*α^2+β^2 := by linear_combination (f*α)*n₁+β*n₂
  have b : l*(f*α^2-β^2)= -(2*α*β) := by linear_combination -β*n₁-α*n₂
  have s : f*α^2-β^2≠0 := by
    intro e
    have g : β^2=0 := by linear_combination ((i-1)/2)*e-(1/2)*a
    have t : β=0 := sq_eq_zero_iff.mp g
    rw [t,zero_pow (by decide),sub_zero] at e
    exact mul_ne_zero q₀ (pow_ne_zero _ (p.resolve_right (not_not.mpr t))) e
  exact ⟨(eq_div_iff s).mpr a,(eq_div_iff s).mpr b⟩

lemma Node.dichotomy [LinearOrder K] [IsStrictOrderedRing K] (o : Node c d f x z y)
    (p : Node c d f (mix i j 0 x z y) (mix l m 0 x z y) (mix s t k x z y)) (s₀ : f≠0)
    (a : ι α*x+ι β*z=1) (b : ι α*mix i j 0 x z y+ι β*mix l m 0 x z y=1) :
    (i=1 ∧ j=0 ∧ l=0 ∧ m=1) ∨
      (i=leftMirror f α β ∧ j= -(f*sideMirror f α β) ∧ l=sideMirror f α β ∧ m= -leftMirror f α β) := by
  obtain ⟨u,v⟩ := normal o.loose a b
  rcases o.signs p s₀ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨e,g⟩ := fixed u v (norm_ne a) (o.multiplier p)
    exact Or.inl ⟨e,by rw [g,mul_zero],g,e⟩
  obtain ⟨e,g⟩ := mirror u v (norm_ne a) s₀
  exact Or.inr ⟨e,by rw [g],g,by rw [e]⟩

end
end SigmaCanto

/-! A normalized node has at most two possible values for the state after a return. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}

def InFrame (K : Type) [Field K] [Algebra K L] (x z y a : L) : Prop :=
  ∃ i j k : K,mix i j k x z y=a

def total (c d f : K) (x z : L) : L :=
  (ι c*x+ι d*z)*z^2/(x^2-ι f*z^2)*x^2

lemma Node.total (o : Node c d f x z y) : SigmaCanto.total c d f x z=y*x^2 := by
  have a : x^2-ι f*z^2≠0 := by
    intro g
    have h : W f=0 := by
      apply transcendental_iff_injective.mp o.ratio
      simp only [W,aeval_C,aeval_X,map_pow,map_sub,map_zero]
      field_simp [o.nz]
      linear_combination g
    simpa [h] using degreeW f
  unfold SigmaCanto.total
  congr 1
  apply (div_eq_iff a).mpr
  have h := o.eqn
  unfold mix at h
  linear_combination -h

theorem Node.few [LinearOrder K] [IsStrictOrderedRing K]
    (o : Node c d f x z y) (s₀ : f≠0) (a : ι α*x+ι β*z=1) :
    ∃ A : L,∀ x' z' y' : L,Node c d f x' z' y' →
      InFrame K x z y x' → InFrame K x z y z' → InFrame K x z y y' →
      ι α*x'+ι β*z'=1 → y'*x'^2=y*x^2 ∨ y'*x'^2=A := by
  let r := leftMirror f α β
  let q := sideMirror f α β
  refine ⟨SigmaCanto.total c d f (mix r (-(f*q)) 0 x z y)
    (mix q (-r) 0 x z y),?_⟩
  rintro _ _ _ p ⟨i,j,r₀,rfl⟩ ⟨l,m,s₁,rfl⟩ ⟨s,t,k,rfl⟩ b
  have d₀ := o.direction (u:=(i,l,s)) (v:=(j,m,t)) (w:=(r₀,s₁,k)) p
  change r₀=0 ∧ s₁=0 at d₀
  obtain ⟨rfl,rfl⟩ := d₀
  rw [←p.total]
  rcases o.dichotomy p s₀ a b with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left
    simpa only [mix,map_one,map_zero,one_mul,zero_mul,add_zero,zero_add] using o.total
  exact Or.inr rfl

end
end SigmaCanto

/-! Frame inclusion and independence are ordinary linear algebra over the coefficient field. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}

def frame (K : Type) [Field K] [Algebra K L] (x z y : L) : Submodule K L :=
  Submodule.span K ({x,z,y} : Set L)

instance finiteFrame (x z y : L) : FiniteDimensional K (frame K x z y) :=
  Module.Finite.span_of_finite _ (by simp)

lemma frame_le : frame K x z y ≤ V ↔ x∈V ∧ z∈V ∧ y∈V := by
  simp only [frame,Submodule.span_le,Set.insert_subset_iff,Set.singleton_subset_iff,
    SetLike.mem_coe]

lemma entries (K : Type) [Field K] [Algebra K L] (x z y : L) :
    x∈frame K x z y ∧ z∈frame K x z y ∧ y∈frame K x z y := frame_le.mp le_rfl

lemma mix_mem (r : x∈V) (s : z∈V) (t : y∈V) (i j k : K) :
    mix i j k x z y∈V := by
  simp only [mix,←Algebra.smul_def]
  exact V.add_mem (V.add_mem (V.smul_mem _ r) (V.smul_mem _ s)) (V.smul_mem _ t)

lemma mem_frame : a∈frame K x z y ↔ InFrame K x z y a := by
  constructor
  · intro p
    obtain ⟨i,u,h,rfl⟩ := Submodule.mem_span_insert.mp p
    obtain ⟨j,v,h',rfl⟩ := Submodule.mem_span_insert.mp h
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp h'
    exact ⟨i,j,k,by simp [mix,Algebra.smul_def,add_assoc]⟩
  rintro ⟨i,j,k,rfl⟩
  obtain ⟨r,s,t⟩ := entries K x z y
  exact mix_mem r s t _ _ _

lemma rank : Loose K x z y ↔ finrank K (frame K x z y)=3 := by
  have h : Loose K x z y ↔ LinearIndependent K ![x,z,y] := by
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro p a l
      have e := p (a 0) (a 1) (a 2) (by
        simpa [Fin.sum_univ_succ,mix,Algebra.smul_def,add_assoc] using l)
      intro i
      fin_cases i <;> simp [e.1,e.2.1,e.2.2]
    intro f i j k a
    have h := f ![i,j,k] (by
      simpa [Fin.sum_univ_succ,mix,Algebra.smul_def,add_assoc] using a)
    exact ⟨h 0,h 1,h 2⟩
  rw [h,linearIndependent_iff_card_eq_finrank_span]
  have g : Set.range ![x,z,y]=({x,z,y} : Set L) := by
    rw [Matrix.range_cons,Matrix.range_cons,Matrix.range_cons,Matrix.range_empty]
    ext r
    simp only [Set.mem_union,Set.mem_singleton_iff,Set.notMem_empty,Set.mem_insert_iff]
    tauto
  rw [g,Fintype.card_fin]
  exact eq_comm

end
end SigmaCanto

/-! A prime occurring to the first power defines a discrete valuation trivial on the coefficient field. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}
open SigmaReed (Price)
variable [LinearOrder L] [IsStrictOrderedRing L]

structure Spot (K : Type) [Field K] [Algebra K L] (y x : L) where
  p : Price L
  unit : ∀ i : K,i≠0 → p.v (algebraMap K L i)=1
  root : p.v x=1
  pos : 0< p.v y
  low : p.v y<1
  gap : ∀ u,p.v u<1 → p.v u≤ p.v y

lemma Spot.scale (o : Spot K y x) (i : K) {t : L} (v : o.p.v t ≤1) :
    o.p.v (ι i*t) ≤1 := by
  by_cases e : i=0
  · simp [e,o.p.zero]
  rwa [o.p.mul,o.unit i e,one_mul]

lemma Spot.integral (o : Spot K y x) (e : a∈frame K y x 1) :
    o.p.v a≤1 := by
  obtain ⟨i,j,k,rfl⟩ := mem_frame.mp e
  exact (o.p.add _ _).trans (max_le ((o.p.add _ _).trans
    (max_le (o.scale i o.low.le) (o.scale j o.root.le))) (o.scale k o.p.one.le))

lemma Spot.other (o : Spot K y x) (a₀ : b∈frame K y x 1)
    (q₀ : z∈frame K y x 1) (h : y*x^2=b*z^2) : o.p.v z=1 ∧ o.p.v b=o.p.v y := by
  have f := congrArg o.p.v h
  simp only [sq,o.p.mul,o.root,mul_one] at f
  have u := o.integral q₀
  have h₀ : o.p.v z=1 := by
    by_contra w
    have v := o.gap _ (lt_of_le_of_ne u w)
    have r := (mul_le_of_le_one_left (mul_nonneg (o.p.nn z) (o.p.nn z)) (o.integral a₀)).trans
      (mul_le_mul v v (o.p.nn z) o.pos.le)
    exact (mul_lt_of_lt_one_right o.pos o.low).not_ge (f.le.trans r)
  rw [h₀,mul_one,mul_one] at f
  exact ⟨h₀,f.symm⟩

end
end SigmaCanto

/-! A common root in the rational parametrization contradicts the cofactor valuation. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}
open SigmaReed (Price)
variable [LinearOrder L] [IsStrictOrderedRing L]

lemma pair_zero (g : z≠0) (r : Transcendental K (x/z))
    (e : ι c*x+ι d*z=0) : c=0 ∧ d=0 := by
  have u : N c d=0 := by
    apply transcendental_iff_injective.mp r
    simp only [N,aeval_C,aeval_X,map_add,map_mul,map_zero]
    field_simp
    linear_combination e
  exact flat (f:=0) (by rw [u];exact dvd_zero _)

lemma Spot.separate (o : Spot K y x) (t₀ : o.p.v z=1)
    (h : Transcendental K (x/z)) (a : y*x^2=mix c d f x z y*z^2) :
    Node c d f x z y := by
  have z₀ : z≠0 := by intro e; simp [e,o.p.zero] at t₀
  refine ⟨z₀,h,a,?_⟩
  intro e
  have g : ι c*x+ι d*z≠0 := by
    intro s
    have h₀ : y≠0 := by intro e; have p := o.pos; simp [e,o.p.zero] at p
    rw [mix,s,zero_add,mul_comm (ι f),mul_assoc] at a
    have b := mul_left_cancel₀ h₀ a
    have h₁ : W f=0 := by
      apply transcendental_iff_injective.mp h
      simp only [W,aeval_C,aeval_X,map_sub,map_pow,map_zero]
      field_simp
      linear_combination b
    simpa [h₁] using degreeW f
  have c₀ : c≠0 := by
    intro u
    have v : d=0 := by simpa [u] using e
    simp [u,v] at g
  have g₁ : y*(ι c*x-ι d*z)=ι c^2*z^2 := by
    apply mul_right_cancel₀ g
    have e' := congrArg (algebraMap K L) e
    simp only [map_pow,map_mul] at e'
    unfold mix at a
    linear_combination (ι c)^2*a-y*z^2*e'
  have p := (o.p.sub (ι c*x) (ι d*z)).trans
    (max_le (o.scale c o.root.le) (o.scale d t₀.le))
  have u := congrArg o.p.v g₁
  simp only [sq,o.p.mul,o.unit _ c₀,t₀,one_mul] at u
  exact o.low.not_ge (u.ge.trans (mul_le_of_le_one_right o.pos.le p))

end
end SigmaCanto

/-! Affine forms are vectors in a three-dimensional space. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}

abbrev Row (K : Type) := K × K × K

def read (a q : L) : Row K →ₗ[K] L where
  toFun r := mix r.1 r.2.1 r.2.2 a q 1
  map_add' r s := by
    simp only [mix,Prod.fst_add,Prod.snd_add,map_add]
    ring
  map_smul' i r := by
    simp [mix,Algebra.smul_def,mul_add,mul_assoc]

lemma read_mix (a q : L) (i j k : K) (u v w : Row K) :
    read a q (i • u+j • v+k • w)=mix i j k (read a q u) (read a q v) (read a q w) := by
  simp only [map_add,map_smul]
  simp only [Algebra.smul_def,mix]

lemma read_mem (a q : L) (u : Row K) : read a q u∈frame K a q 1 :=
  mem_frame.mpr ⟨u.1,u.2.1,u.2.2,rfl⟩

lemma read_zero (a q : L) (p : Free K a q) (h : read a q u=0) : u=0 := by
  have e := p u.1 u.2.1 u.2.2 h
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

def Independent (X₀ Z₀ Y₀ : Row K) :=
  ∀ i j k : K,i • X₀+j • Z₀+k • Y₀=0 → i=0 ∧ j=0 ∧ k=0

lemma Independent.spans (e : Independent u v w) (r : Row K) :
    ∃ i j k : K,i • u+j • v+k • w=r := by
  have t : LinearIndependent K ![u,v,w] := by
    apply Fintype.linearIndependent_iff.mpr
    intro a p
    have z := e (a 0) (a 1) (a 2) (by simpa [Fin.sum_univ_succ,add_assoc] using p)
    intro i
    fin_cases i <;> simp [z.1,z.2.1,z.2.2]
  have s : Submodule.span K (Set.range ![u,v,w])=⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_span_eq_card t,finrank_top]
    simp [finrank_prod]
  have p : r∈Submodule.span K (Set.range ![u,v,w]) := by rw [s]; exact Submodule.mem_top
  obtain ⟨a,h⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp p
  exact ⟨a 0,a 1,a 2,by simpa [Fin.sum_univ_succ,add_assoc] using h⟩

end
end SigmaCanto

/-! A basis of forms gives the same frame as the prime pair. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}

lemma Independent.coord (h : Independent u v w) (a q : L) (r : Row K) :
    read a q r∈frame K (read a q u) (read a q v) (read a q w) := by
  obtain ⟨i,j,k,rfl⟩ := h.spans r
  exact mem_frame.mpr ⟨i,j,k,(read_mix a q i j k u v w).symm⟩

lemma Independent.frame_eq (h : Independent u v w) (a q : L) :
    frame K (read a q u) (read a q v) (read a q w)=frame K a q 1 := by
  apply le_antisymm (frame_le.mpr ⟨read_mem _ _ _,read_mem _ _ _,read_mem _ _ _⟩)
  apply frame_le.mpr
  have t (r : Row K) : mix r.1 r.2.1 r.2.2 a q 1∈
      frame K (read a q u) (read a q v) (read a q w) := h.coord a q r
  exact ⟨by simpa [mix] using t (1,0,0),by simpa [mix] using t (0,1,0),
    by simpa [mix] using t (0,0,1)⟩

lemma dependent {M : Type} [AddCommGroup M] [Module K M] {A B C : M}
    (p : ∀ i j : K,i • A+j • B=0 → i=0 ∧ j=0)
    (s : ¬∀ i j k : K,i • A+j • B+k • C=0 → i=0 ∧ j=0 ∧ k=0) :
    ∃ i j : K,i • A+j • B=C := by
  push Not at s
  obtain ⟨i,j,k,e,t⟩ := s
  have k₀ : k≠0 := by
    intro r
    rw [r,zero_smul,add_zero] at e
    exact t (p i j e).1 (p i j e).2 r
  refine ⟨-(k⁻¹*i),-(k⁻¹*j),?_⟩
  rw [neg_smul,neg_smul,mul_smul,mul_smul,←neg_add,←smul_add,
    eq_neg_of_add_eq_zero_left e,smul_neg,inv_smul_smul₀ k₀,neg_neg]

end
end SigmaCanto

/-! Two linear cofactors in the same two-dimensional span force a cubic equation for the ratio. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}

def binary (i j k l : K) := C i*X^3+C j*X^2-(C k*X+C l)

lemma binary_zero (e : binary i j k l=0) : i=0 ∧ j=0 := by
  have a := congrArg (fun p : K[X] => p.coeff 3) e
  have b := congrArg (fun p : K[X] => p.coeff 2) e
  simp [binary,coeff_X_pow] at a b
  exact ⟨a,b⟩

lemma binary_eq (g : z≠0) (r : y*x^2=b*z^2)
    (e : ι i*x+ι j*z=y) (h : ι k*x+ι l*z=b) :
    aeval (x/z) (binary i j k l)=0 := by
  subst y b
  simp only [binary,map_sub,map_mul,map_pow,map_add,aeval_C,aeval_X]
  field_simp
  linear_combination r

lemma algebraic_pair (g : z≠0) (r : y*x^2=b*z^2) (s : y≠0)
    (e : ι i*x+ι j*z=y) (h : ι k*x+ι l*z=b) :
    IsAlgebraic K (x/z) := by
  refine ⟨binary i j k l,fun v => ?_,binary_eq g r e h⟩
  obtain ⟨rfl,rfl⟩ := binary_zero v
  exact s (by simp [←e])

lemma finite_zeros {P : K[X]} (g : P≠0) : {t : L | aeval t P=0}.Finite := by
  have s : P.map (algebraMap K L)≠0 := by
    exact fun h => g (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective K L)
      (h.trans (Polynomial.map_zero _).symm))
  classical
  exact (P.map (algebraMap K L)).roots.toFinset.finite_toSet.subset fun t e => by
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots s,IsRoot,eval_map,←aeval_def]
    exact e

end
end SigmaCanto

/-! An algebraic ratio in a spanning basis is a root of the fixed quadratic. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}

lemma scale_alg (h : IsAlgebraic K (x/z)) (s : IsAlgebraic K (y/z)) (g : z≠0)
    (mem : a∈frame K x z y) : IsAlgebraic K (a/z) := by
  obtain ⟨i,j,k,rfl⟩ := mem_frame.mp mem
  have t : mix i j k x z y/z=ι i*(x/z)+ι j+ι k*(y/z) := by
    unfold mix
    field_simp
  rw [t]
  exact (((isAlgebraic_algebraMap i).mul h).add (isAlgebraic_algebraMap j)).add
    ((isAlgebraic_algebraMap k).mul s)

lemma exceptional (h : IsAlgebraic K (x/z)) (g : z≠0)
    (p : y*x^2=mix c d f x z y*z^2) (e : frame K x z y=frame K a q 1)
    (t : Transcendental K (a*q^2)) : aeval (x/z) (W f)=0 := by
  by_contra n
  simp only [W,map_sub,map_pow,aeval_C,aeval_X] at n
  have s : IsAlgebraic K (y/z) := by
    have w : y/z=(ι c*(x/z)+ι d)*((x/z)^2-ι f)⁻¹ := by
      rw [←div_eq_mul_inv]
      apply (eq_div_iff n).mpr
      unfold mix at p
      field_simp
      linear_combination p
    rw [w]
    exact (((isAlgebraic_algebraMap c).mul h).add (isAlgebraic_algebraMap d)).mul
      (((h.pow 2).sub (isAlgebraic_algebraMap f)).inv)
  have o := entries K a q 1
  rw [←e] at o
  have l : IsAlgebraic K z := by
    simpa using (scale_alg h s g o.2.2).inv
  have u {p : L} (r : p∈frame K x z y) : IsAlgebraic K p := by
    simpa [g] using (scale_alg h s g r).mul l
  exact t ((u o.1).mul ((u o.2.1).pow 2))

end
end SigmaCanto

/-! A transcendental ratio forces a three-dimensional frame. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}

lemma cap (K : Type) [Field K] [Algebra K L] (a q : L) : finrank K (frame K a q 1)≤3 := by
  classical
  apply (finrank_span_le_card ({a,q,1} : Set L)).trans
  simp only [Set.toFinset_insert,Set.toFinset_singleton]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

lemma maximal (r : Loose K x z y) (p : frame K x z y ≤ frame K a q 1) :
    Free K a q := by
  have e := Submodule.eq_of_le_of_finrank_le p ((cap K a q).trans (rank.mp r).ge)
  exact (rank (K:=K) (x:=a) (z:=q) (y:=1)).mpr (by rw [←e,←rank]; exact r)

lemma not_small [LinearOrder L] [IsStrictOrderedRing L] (u : Transcendental K (x/z)) (e : y*x^2=b*z^2)
    (z₀ : z≠0) (y₀ : y≠0) :
    Loose K x z y ∨ Loose K x z b := by
  by_contra! g
  have r (t : L) (h : ¬Loose K x z t) : ∃ i j : K,ι i*x+ι j*z=t := by
    obtain ⟨i,j,w⟩ := dependent (A:=x) (B:=z) (C:=t) (K:=K) (fun i j e =>
      pair_zero z₀ u (by simpa only [Algebra.smul_def] using e)) (fun l =>
        h fun i j k v => l _ _ _ (by simpa only [Algebra.smul_def,mix] using v))
    exact ⟨i,j,by simpa only [Algebra.smul_def] using w⟩
  obtain ⟨i,j,p⟩ := r _ g.1
  obtain ⟨k,l,q⟩ := r _ g.2
  exact u (algebraic_pair z₀ e y₀ p q)

end
end SigmaCanto

/-! Two valid rules at a nonalgebraic state. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}

structure Split (X₀ Z₀ Y₀ B₀ : Row K) (a q : L) : Prop where
  big : Transcendental K (a*q^2)
  x : read a q X₀ ≠ 0
  y : read a q Y₀ ≠ 0
  z : read a q Z₀ ≠ 0
  b : read a q B₀ ≠ 0
  first : form a q 1=read a q Y₀*(read a q X₀)^2
  second : form a q 1=read a q B₀*(read a q Z₀)^2

def quotient (X₀ Z₀ : Row K) (a q : L) := read a q X₀ / read a q Z₀

lemma Split.exchange (o : Split X₀ Z₀ Y₀ B₀ a q) :
    Split Z₀ X₀ B₀ Y₀ a q := ⟨o.big,o.z,o.b,o.x,o.y,o.second,o.first⟩

lemma exchange (X₀ Z₀ : Row K) (a q : L) : quotient Z₀ X₀ a q=(quotient X₀ Z₀ a q)⁻¹ := by
  rw [quotient,quotient,inv_div]

lemma Split.frame [LinearOrder L] [IsStrictOrderedRing L] (o : Split X₀ Z₀ Y₀ B₀ a q)
    (h : Transcendental K (quotient X₀ Z₀ a q)) : Free K a q := by
  rcases not_small h (o.first.symm.trans o.second) o.z o.y with g|g <;>
    exact maximal g (frame_le.mpr ⟨read_mem _ _ _,read_mem _ _ _,read_mem _ _ _⟩)

lemma Split.root (o : Split X₀ Z₀ Y₀ B₀ a q)
    (h : IsAlgebraic K (quotient X₀ Z₀ a q)) (w : Independent X₀ Z₀ Y₀)
    (p : c • X₀+d • Z₀+f • Y₀=B₀) : aeval (quotient X₀ Z₀ a q) (W f)=0 := by
  have b := o.first.symm.trans o.second
  rw [←p,read_mix] at b
  exact exceptional h o.z b (w.frame_eq _ _) o.big

end
end SigmaCanto

/-! Two dependent triples give a finite list even without a hypothesis on the ratio. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}

def Outcomes (L : Type) [Field L] [Algebra K L] (X₀ Z₀ Y₀ B₀ : Row K) : Set L :=
  {r | ∃ a q : L,Split X₀ Z₀ Y₀ B₀ a q ∧ quotient X₀ Z₀ a q=r}

lemma dep_read (e : i • X₀+j • Z₀=Y₀) (a q : L) :
    ι i*read a q X₀+ι j*read a q Z₀=read a q Y₀ := by
  rw [←e,map_add,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def]

lemma collapse (u : ¬Independent X₀ Z₀ Y₀) (v : ¬Independent Z₀ X₀ B₀) :
    (Outcomes L X₀ Z₀ Y₀ B₀).Finite := by
  rcases (Outcomes L X₀ Z₀ Y₀ B₀).eq_empty_or_nonempty with e|⟨_,a,q,o,_⟩
  · rw [e]
    exact Set.finite_empty
  by_cases h : ∀ i j : K,i • X₀+j • Z₀=0 → i=0 ∧ j=0
  · obtain ⟨i,j,s⟩ := dependent h u
    obtain ⟨l,k,t⟩ := dependent (A:=Z₀) (B:=X₀) (K:=K)
      (fun i j r => (h j i ((add_comm _ _).trans r)).symm) v
    rw [add_comm] at t
    have w : binary i j k l≠0 := by
      intro p
      obtain ⟨rfl,rfl⟩ := binary_zero p
      exact o.y (by simp [←s])
    apply (finite_zeros (L:=L) w).subset
    rintro _ ⟨a,q,p,rfl⟩
    exact binary_eq p.z (p.first.symm.trans p.second) (dep_read s a q) (dep_read t a q)
  push Not at h
  obtain ⟨i,j,e,w⟩ := h
  have b : i≠0 := by
    intro f
    have m := dep_read e a q
    rw [map_zero,f,map_zero,zero_mul,zero_add] at m
    exact w f ((FaithfulSMul.algebraMap_injective K L)
      (((mul_eq_zero.mp m).resolve_right o.z).trans (map_zero _).symm))
  apply (Set.finite_singleton (-(ι j)/ι i)).subset
  rintro _ ⟨a,q,p,rfl⟩
  change read a q X₀/read a q Z₀=_
  have l := dep_read e a q
  rw [map_zero] at l
  apply (div_eq_div_iff p.z ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K L)).mpr b)).mpr
  linear_combination l

end
end SigmaCanto

/-! For fixed rules every algebraic ratio belongs to a common finite list. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}

theorem algebraic (X₀ Z₀ Y₀ B₀ : Row K) :
    {t ∈ Outcomes L X₀ Z₀ Y₀ B₀ | IsAlgebraic K t}.Finite := by
  by_cases h : Independent X₀ Z₀ Y₀
  · obtain ⟨c,d,f,p⟩ := h.spans B₀
    have g : W f≠0 := fun e => by simpa [e] using degreeW f
    apply (finite_zeros (L:=L) g).subset
    rintro _ ⟨⟨a,q,u,rfl⟩,s⟩
    exact u.root s h p
  by_cases t : Independent Z₀ X₀ B₀
  · obtain ⟨c,d,f,p⟩ := t.spans Y₀
    have g : W f≠0 := fun e => by simpa [e] using degreeW f
    apply ((finite_zeros (L:=L) g).image fun a => a⁻¹).subset
    rintro _ ⟨⟨a,q,u,rfl⟩,s⟩
    exact ⟨quotient Z₀ X₀ a q,u.exchange.root (by rw [exchange]; exact s.inv) t p,
      by simp only [exchange Z₀ X₀]⟩
  exact (collapse h t).subset fun _ a => a.1

end
end SigmaCanto

/-! A normalization forced at a free point holds for the two forms everywhere. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}
variable [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]

omit [LinearOrder L] [IsStrictOrderedRing L] in
lemma normalize (o : Node c d f x z y)
    (h : Free K a q) (u : frame K x z y=frame K a q 1)
    (p : form a q 1=y*x^2) : f≠0 ∧ ∃ α β : K,ι α*x+ι β*z=1 := by
  have g := entries K a q 1
  rw [←u] at g
  obtain ⟨i,j,k,e₁⟩ := mem_frame.mp g.1
  obtain ⟨l,m,n,e₂⟩ := mem_frame.mp g.2.1
  obtain ⟨r,s,t,e₃⟩ := mem_frame.mp g.2.2
  have e := vertex (u:=(i,l,r)) (v:=(j,m,s)) (w:=(k,n,t)) o h e₁ e₂ e₃ p
  exact ⟨e.1,r,s,e.2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L] in
lemma propagate (h : Free K a q) (p : ι α*read a q X₀+ι β*read a q Z₀=1)
    (a' q' : L) : ι α*read a' q' X₀+ι β*read a' q' Z₀=1 := by
  have one (s t : L) : read s t ((0,0,1) : Row K)=1 := by
    change mix (0:K) 0 1 s t 1=_
    simp [mix]
  have g : α • X₀+β • Z₀=(0,0,1) := by
    apply sub_eq_zero.mp
    apply read_zero a q h
    rw [map_sub,one,map_add,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def,p,sub_self]
  rw [dep_read g,one]

end
end SigmaCanto

/-! A fixed orientation yields a two-value bound throughout all later subframes. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}
variable [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]

def Rare (X₀ Z₀ Y₀ B₀ : Row K) (a q : L) : Prop :=
  ∃ A : L,∀ s t : L, Split X₀ Z₀ Y₀ B₀ s t →
    Transcendental K (quotient X₀ Z₀ s t) → frame K s t 1≤ frame K a q 1 →
    form s t 1=form a q 1 ∨ form s t 1=A

theorem oriented (o : Split X₀ Z₀ Y₀ B₀ a q)
    (h : Transcendental K (quotient X₀ Z₀ a q)) (u : Independent X₀ Z₀ Y₀)
    (w : Spot K (read a q Y₀) (read a q X₀)) (v : w.p.v (read a q Z₀)=1) :
    Rare X₀ Z₀ Y₀ B₀ a q := by
  obtain ⟨c,d,f,g⟩ := u.spans B₀
  have valid {s t : L} (p : Split X₀ Z₀ Y₀ B₀ s t) :
      read s t Y₀*read s t X₀^2=
        mix c d f (read s t X₀) (read s t Z₀) (read s t Y₀)*read s t Z₀^2 := by
    rw [←read_mix,g,←p.first,←p.second]
  have r := w.separate v h (valid o)
  obtain ⟨f₀,α,β,e⟩ := normalize r (o.frame h) (u.frame_eq a q) o.first
  obtain ⟨A,b⟩ := r.few f₀ e
  refine ⟨A,fun s t p z j => ?_⟩
  rw [p.first,o.first]
  rw [←u.frame_eq a q] at j
  exact b _ _ _ ⟨p.z,z,valid p,r.sep⟩
    (mem_frame.mp (j (read_mem _ _ _))) (mem_frame.mp (j (read_mem _ _ _)))
    (mem_frame.mp (j (read_mem _ _ _))) (propagate (o.frame h) e s t)

end
end SigmaCanto

/-! The prime valuation works for either orientation of the cubic. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}
variable [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]

omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L] in
lemma lift_loose (p : Loose K (read a q X₀) (read a q Z₀) (read a q Y₀)) :
    Independent X₀ Z₀ Y₀ := by
  intro i j k e
  apply p
  rw [←read_mix,e,map_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L] in
lemma trans_inv (u : Transcendental K (quotient X₀ Z₀ a q)) :
    Transcendental K (quotient Z₀ X₀ a q) := by
  rw [exchange]
  exact fun v => u (by simpa using v.inv)

theorem Split.rare (o : Split X₀ Z₀ Y₀ B₀ a q)
    (u : Transcendental K (quotient X₀ Z₀ a q))
    (s : SigmaCanto.frame K a q 1≤ SigmaCanto.frame K (read a q Y₀) (read a q X₀) 1)
    (v : Spot K (read a q Y₀) (read a q X₀)) : Rare X₀ Z₀ Y₀ B₀ a q := by
  obtain ⟨p,t⟩ := v.other (s (read_mem _ _ B₀)) (s (read_mem _ _ Z₀))
    (o.first.symm.trans o.second)
  rcases not_small u (o.first.symm.trans o.second) o.z o.y with r|r
  · exact oriented o u (lift_loose r) v p
  have r' : Loose K (read a q Z₀) (read a q X₀) (read a q B₀) := by
    intro i j k h
    have b := r j i k (by unfold mix at h ⊢;rw [add_comm (ι j*_),h])
    exact ⟨b.2.1,b.1,b.2.2⟩
  let w : Spot K (read a q B₀) (read a q Z₀) :=
    ⟨v.p,v.unit,p,by rw [t]; exact v.pos,by rw [t]; exact v.low,
      fun x h => (v.gap x h).trans_eq t.symm⟩
  obtain ⟨A,b⟩ := oriented o.exchange (trans_inv u) (lift_loose r') w v.root
  exact ⟨A,fun s t h g => b s t h.exchange (trans_inv g)⟩

end
end SigmaCanto

/-! A decreasing family of frames cannot exhibit a transcendental ambiguity three times for the same pair of rules. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}
variable [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]
variable {A Q : ℕ → L}

structure Flow (K : Type) [Field K] [Algebra K L] (A Q : ℕ → L) : Prop where
  up : Function.Injective (fun i => form (A i) (Q i) 1)
  down : Antitone (fun i => frame K (A i) (Q i) 1)
  test : ∀ i,Free K (A i) (Q i) → Nonempty (Spot K (A i) (Q i))

def times (A Q : ℕ → L) (X₀ Z₀ Y₀ B₀ : Row K) : Set ℕ :=
  {i | Split X₀ Z₀ Y₀ B₀ (A i) (Q i) ∧
    read (A i) (Q i) Y₀=A (i+1) ∧ read (A i) (Q i) X₀=Q (i+1) ∧
    Transcendental K (quotient X₀ Z₀ (A i) (Q i))}

theorem Flow.no_three (o : Flow K A Q) {i j k : ℕ}
    (u : i∈times A Q X₀ Z₀ Y₀ B₀) (v : j∈times A Q X₀ Z₀ Y₀ B₀)
    (w : k∈times A Q X₀ Z₀ Y₀ B₀) (a : i< j) (b : j< k) : False := by
  obtain ⟨h,e,f,r⟩ := u
  have d := v.1.frame v.2.2.2
  have g : Free K (A (i+1)) (Q (i+1)) := maximal d (o.down a)
  have z : frame K (A (i+1)) (Q (i+1)) 1=frame K (A i) (Q i) 1 :=
    Submodule.eq_of_le_of_finrank_le (o.down (Nat.le_succ i))
      ((cap K _ _).trans (rank.mp g).ge)
  have p : frame K (A i) (Q i) 1 ≤
      frame K (read (A i) (Q i) Y₀) (read (A i) (Q i) X₀) 1 := by rw [e,f,z]
  obtain ⟨t⟩ := o.test (i+1) g
  rw [←e,←f] at t
  obtain ⟨R,s⟩ := h.rare r p t
  have c : i< k := a.trans b
  have a' := (s _ _ v.1 v.2.2.2 (o.down a.le)).resolve_left fun x => a.ne' (o.up x)
  have b' := (s _ _ w.1 w.2.2.2 (o.down c.le)).resolve_left fun x => c.ne' (o.up x)
  exact b.ne (o.up (a'.trans b'.symm))

end
end SigmaCanto

/-! A finite affine menu has only finitely many competing square-root ratios on a flow. -/

namespace SigmaCanto
noncomputable section
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {c d f i j k r s t : K} {x y z b : L}
local notation "ι" => algebraMap K L
variable {u v w X₀ Z₀ Y₀ B₀ : K × K × K}
variable {a q : L}
variable {l m g h n p r' s' t' : K} {x' y' z' : L}
variable {α β : K}
open Module
variable {V : Submodule K L}
variable [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]
variable {A Q : ℕ → L}

def options (A Q : ℕ → L) (X₀ Z₀ Y₀ B₀ : Row K) : Set L :=
  {t | ∃ i,Split X₀ Z₀ Y₀ B₀ (A i) (Q i) ∧
    read (A i) (Q i) Y₀=A (i+1) ∧ read (A i) (Q i) X₀=Q (i+1) ∧
    quotient X₀ Z₀ (A i) (Q i)=t}

theorem Flow.ratios (o : Flow K A Q) (X₀ Z₀ Y₀ B₀ : Row K) :
    (options A Q X₀ Z₀ Y₀ B₀).Finite := by
  have v : (times A Q X₀ Z₀ Y₀ B₀).Finite := by
    by_contra w
    have d : (times A Q X₀ Z₀ Y₀ B₀).Infinite := w
    obtain ⟨i,r⟩ := d.nonempty
    obtain ⟨j,s,u⟩ := d.exists_gt i
    obtain ⟨k,t,g⟩ := d.exists_gt j
    exact o.no_three r s t u g
  apply ((algebraic (L:=L) X₀ Z₀ Y₀ B₀).union
    (v.image fun i => quotient X₀ Z₀ (A i) (Q i))).subset
  rintro _ ⟨i,e,a,b,rfl⟩
  by_cases z : IsAlgebraic K (quotient X₀ Z₀ (A i) (Q i))
  · exact Or.inl ⟨⟨_,_,e,rfl⟩,z⟩
  exact Or.inr ⟨i,⟨e,a,b,z⟩,rfl⟩

theorem Flow.menu (o : Flow K A Q) {I : Type} [Finite I] (X Y : I → Row K) :
    (⋃ i,⋃ j,options A Q (X i) (X j) (Y i) (Y j)).Finite :=
  Set.finite_iUnion fun i => Set.finite_iUnion fun j => o.ratios (X i) (X j) (Y i) (Y j)

end
end SigmaCanto

#print axioms SigmaCanto.vertex
#print axioms SigmaCanto.Node.few
#print axioms SigmaCanto.Spot.separate
#print axioms SigmaCanto.algebraic
#print axioms SigmaCanto.Flow.no_three
#print axioms SigmaCanto.Flow.menu
