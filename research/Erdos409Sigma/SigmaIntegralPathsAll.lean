import SigmaLatticeAll
import SigmaTurningAll

/-! A nonconstant rational polynomial taking primes at more nodes than its degree takes two coprime values. Every cleared numerator therefore has content dividing the denominator. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}

def PrimeSamples (P : ℚ[X]) (S : Finset ℕ) :=
  0< P.natDegree ∧ P.natDegree< S.card ∧
    ∀ t∈S,∃ p : ℕ,p.Prime ∧ P.eval (t:ℚ)=p

lemma PrimeSamples.distinct (w : PrimeSamples P S) :
    ∃ i∈S,∃ j∈S,∃ p q : ℕ,p.Coprime q ∧ P.eval (i:ℚ)=p ∧ P.eval (j:ℚ)=q := by
  obtain ⟨i,c⟩ := card_pos.mp (w.1.trans w.2.1)
  obtain ⟨p,k,e⟩ := w.2.2 _ c
  by_contra r
  have z : P-C (p:ℚ)≠0 := by
    intro h
    have := w.1
    rw [sub_eq_zero.mp h,natDegree_C] at this
    omega
  have h := SigmaTurning.roots S _ (fun j => (j:ℚ)) z (by
    intro j a
    obtain ⟨q,y,d⟩ := w.2.2 _ a
    have f : p=q := by
      by_contra n
      exact r ⟨i,c,j,a,p,q,(Nat.coprime_primes k y).mpr n,e,d⟩
    rw [eval_sub,eval_C,d,f,sub_self]) (fun _ _ _ _ t => Nat.cast_injective t)
  rw [natDegree_sub_C] at h
  exact (not_le.mpr w.2.1) h

lemma content_value (F : ℤ[X]) (i : ℤ) : F.content∣F.eval i := by
  obtain ⟨G,h⟩ := dvd_content_iff_C_dvd.mp (dvd_refl F.content : F.content∣F.content)
  exact ⟨G.eval i,by rw [congrArg (eval i) h,eval_mul,eval_C]⟩

lemma PrimeSamples.content (w : PrimeSamples P S) (h : Represents F D P) :
    F.content∣(D:ℤ) := by
  obtain ⟨i,_,j,_,p,q,c,e,d⟩ := w.distinct
  have v : F.content.natAbs∣D*p := by
    have b := content_value F i
    rw [h.eval (x:=(p:ℤ)) (by simpa using e),←Int.natAbs_dvd_natAbs,
      Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at b
    exact b
  have y : F.content.natAbs∣D*q := by
    have b := content_value F j
    rw [h.eval (x:=(q:ℤ)) (by simpa using d),←Int.natAbs_dvd_natAbs,
      Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at b
    exact b
  have l := Nat.dvd_gcd v y
  rw [Nat.gcd_mul_left,c.gcd_eq_one,mul_one] at l
  rwa [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

#print axioms PrimeSamples.distinct
#print axioms content_value
#print axioms PrimeSamples.content
end
end SigmaIntegralPaths

/-! Separate the two factors of an integral polynomial of the form P Q². Both are integral whenever each takes prime values at enough inputs. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}

def Whole (P : ℚ[X]) := ∃ F : ℤ[X], F.map (Int.castRingHom ℚ)=P

lemma PrimeSamples.clear (w : PrimeSamples P S) : ∃ D : ℕ,0< D ∧ ∃ F,Represents F D P := by
  have a (t) (j : t∈S) : t≤(S.sup id)^2 ∧ IntegralAt P t := by
    obtain ⟨p,_,e⟩ := w.2.2 t j
    exact ⟨(show t≤ S.sup id from Finset.le_sup (f:=id) j).trans (Nat.le_self_pow (by decide) _),
      p,by simpa using e⟩
  obtain ⟨D,p,_,b⟩ := SigmaLattice.denominator _ le_rfl w.2.1 a
  exact ⟨D,p,b⟩

lemma cancel (p : 0< D) (e : Represents F D P) (v : C (D:ℤ)∣F) : Whole P := by
  obtain ⟨G,rfl⟩ := v
  unfold Represents at e
  simp only [Polynomial.map_mul,map_C,Int.coe_castRingHom,Int.cast_natCast] at e
  exact ⟨G,mul_left_cancel₀ (C_ne_zero.mpr (by exact_mod_cast p.ne')) e⟩

lemma product (e : Represents F D P) (y : Represents G E Q) (s : Whole (P*Q^2)) :
    C ((D:ℤ)*E^2)∣F*G^2 := by
  obtain ⟨J,h⟩ := s
  refine ⟨J,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  unfold Represents at e y
  rw [Polynomial.map_mul,Polynomial.map_pow,e,y,Polynomial.map_mul,h,map_C]
  simp only [Int.coe_castRingHom,Int.cast_natCast,map_mul,map_pow]
  ring

theorem factors (w : PrimeSamples P S) (z : PrimeSamples Q S) (s : Whole (P*Q^2)) :
    Whole P ∧ Whole Q := by
  obtain ⟨D,p,F,e⟩ := w.clear
  obtain ⟨E,q,G,y⟩ := z.clear
  have r := dvd_content_iff_C_dvd.mpr (product e y s)
  rw [content_mul,sq G,content_mul,←sq] at r
  have a : (D:ℤ)∣F.content :=
    (mul_dvd_mul_iff_right (pow_ne_zero 2 (show (E:ℤ)≠0 by omega))).mp
      (r.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (z.content y) 2)))
  have b : (E:ℤ)^2∣G.content^2 :=
    (mul_dvd_mul_iff_left (show (D:ℤ)≠0 by omega)).mp
      (r.trans (mul_dvd_mul_right (w.content e) _))
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_pow,
    Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0),Int.natAbs_dvd_natAbs] at b
  exact ⟨cancel p e (dvd_content_iff_C_dvd.mp a),cancel q y (dvd_content_iff_C_dvd.mp b)⟩

#print axioms PrimeSamples.clear
#print axioms cancel
#print axioms product
#print axioms factors
end
end SigmaIntegralPaths

/-! Extract integrality for just one polynomial on a progression. All the retained samples are represented by nonnegative integers in the new coordinate. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}

def affine (u v : ℕ) := (SigmaLattice.line u v).map (Int.castRingHom ℚ)
def within (P : ℚ[X]) (u v : ℕ) := P.comp (affine u v)

lemma affine_deg (u : ℕ) (h : 0< v) : (affine u v).natDegree=1 := by
  rw [affine,natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective,
    SigmaLattice.line_degree _ h]

lemma within_deg (P : ℚ[X]) (u : ℕ) (h : 0< v) :
    (within P u v).natDegree=P.natDegree := by
  rw [within,natDegree_comp,affine_deg u h,mul_one]

lemma within_eval (P : ℚ[X]) (u v i : ℕ) :
    (within P u v).eval (i:ℚ)=P.eval ((u+v*i:ℕ):ℚ) := by
  simp [within,affine,eval_comp,SigmaLattice.line]

lemma within_whole (p : 0< D) (e : Represents F D P)
    (b : C (D:ℤ)∣F.comp (SigmaLattice.line u v)) : Whole (within P u v) := by
  apply cancel p _ b
  unfold Represents at *
  rw [Polynomial.map_comp,e,mul_comp,C_comp]
  rfl

structure Kept (P : ℚ[X]) (S T : Finset ℕ) (u v : ℕ) : Prop where
  pos : 0< v
  from_set : ∀ i∈T,u+v*i∈S
  integral : Whole (within P u v)

theorem keep (d h : ℕ) (a : 0< d) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ P : ℚ[X],P.natDegree=d → ∀ S : Finset ℕ,d< S.card →
      (∀ t∈S,t≤ N^2 ∧ IntegralAt P t) →
      ∃ T u v,Kept P S T u v ∧ S.card^h≤ N*T.card^h := by
  filter_upwards [SigmaLattice.divisors (d*(d+1)) (d*h) (by positivity)] with N l
  intro P z S x g
  obtain ⟨D,r,s,F,e⟩ := SigmaLattice.denominator d z.le x g
  have j : SigmaLattice.Values F D S := by
    intro t i
    obtain ⟨m,o⟩ := (g t i).2
    rw [e.eval o]
    exact dvd_mul_right _ _
  obtain ⟨U,sub,n,y⟩ := SigmaLattice.extract r ((e.deg r).trans z).le j
  have b : 0< U.card := Nat.pos_of_mul_pos_right ((a.trans x).trans_le n)
  obtain ⟨u,v,T,c,q,k,f⟩ := SigmaLattice.lift y (card_pos.mp b)
  refine ⟨T,u,v,⟨c,fun _ j => sub (f _ j),within_whole r e k⟩,?_⟩
  apply (Nat.pow_le_pow_left n h).trans
  rw [mul_pow,q,←pow_mul,mul_comm]
  exact Nat.mul_le_mul_right _ (l D s)

#print axioms affine_deg
#print axioms within_deg
#print axioms within_eval
#print axioms within_whole
#print axioms keep
end
end SigmaIntegralPaths

/-! The common change of input preserves the transition identities. The leading coefficient of the state is exactly conserved along the resulting path. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}

def adjust (u v : ℕ) (f : Frame) : Frame := (within f.1 u v,within f.2 u v)

lemma adjust_start (u v : ℕ) (f : Frame) :
    start (adjust u v f)=within (start f) u v := by
  simp only [start,adjust,within,mul_comp,pow_comp]

lemma adjust_finish (u v : ℕ) (f : Frame) :
    finish (adjust u v f)=within (finish f) u v := by
  simp only [finish,adjust,within,sub_comp,mul_comp,add_comp,pow_comp,one_comp]

lemma adjust_step (u v : ℕ) (e : start g=finish f) :
    start (adjust u v g)=finish (adjust u v f) := by
  rw [adjust_start,adjust_finish,e]

lemma degree (a : 0< f.1.natDegree) (b : 0< f.2.natDegree) :
    (start f).natDegree=total f := by
  rw [start,natDegree_mul (SigmaTurning.nz_polynomial b)
    (pow_ne_zero 2 (SigmaTurning.nz_polynomial a)),natDegree_pow]
  rfl

theorem lead (a : 0< f.1.natDegree) (b : 0< f.2.natDegree) :
    (finish f).leadingCoeff=(start f).leadingCoeff := by
  have d : f.1.natDegree<(f.1^2).natDegree := by rw [natDegree_pow];omega
  have t := natDegree_add_eq_left_of_natDegree_lt d
  have e : (1:ℚ[X]).natDegree<(f.1^2+f.1).natDegree := by rw [natDegree_one,t];omega
  have g : (1:ℚ[X]).natDegree< f.2.natDegree := by rw [natDegree_one];exact b
  have x := natDegree_add_eq_left_of_natDegree_lt g
  have y := natDegree_add_eq_left_of_natDegree_lt e
  have u : (1:ℚ[X]).natDegree<((f.2+1)*(f.1^2+f.1+1)).natDegree := by
    rw [natDegree_one,natDegree_mul (SigmaTurning.nz_polynomial (by rw [x];exact b))
      (SigmaTurning.nz_polynomial (by rw [y,t];omega)),x];omega
  rw [finish,leadingCoeff_sub_of_degree_lt (degree_lt_degree u),start,leadingCoeff_mul,
    leadingCoeff_mul,leadingCoeff_add_of_degree_lt' (degree_lt_degree e),
    leadingCoeff_add_of_degree_lt' (degree_lt_degree d),
    leadingCoeff_add_of_degree_lt' (degree_lt_degree g)]

#print axioms adjust_start
#print axioms adjust_finish
#print axioms adjust_step
#print axioms degree
#print axioms lead
end
end SigmaIntegralPaths

/-! After a single integral substitution, the input state, the two prime coordinates and the next state all have integral coefficients. No loss of samples is needed for subsequent transfers. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}

structure Path (K : ℕ) (Z : ℕ → Frame) : Prop where
  step : ∀ i< K,start (Z (i+1))=finish (Z i)
  active : ∀ i≤ K,0<(Z i).1.natDegree ∧ 0<(Z i).2.natDegree

def Supported (K : ℕ) (Z : ℕ → Frame) (S : Finset ℕ) :=
  ∀ i≤ K,PrimeSamples (Z i).1 S ∧ PrimeSamples (Z i).2 S

def Integral (K : ℕ) (Z : ℕ → Frame) :=
  ∀ i≤ K,Whole (Z i).1 ∧ Whole (Z i).2

lemma Path.change (w : Path K Z) (u : ℕ) (p : 0< v) :
    Path K (fun i => adjust u v (Z i)) := by
  refine ⟨fun i j => adjust_step _ _ (w.step i j),?_⟩
  intro i j
  simp only [adjust,within_deg _ _ p]
  exact w.active i j

lemma Path.fixed (w : Path K Z) (j : i≤ K) :
    (start (Z i)).leadingCoeff=(start (Z 0)).leadingCoeff := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨a,b⟩ := w.active i (by omega)
    rw [w.step i j,lead a b,ih (by omega)]

lemma next_whole (x : Whole f.1) (y : Whole f.2) : Whole (finish f) := by
  obtain ⟨F,h⟩ := x
  obtain ⟨G,k⟩ := y
  refine ⟨(G+1)*(F^2+F+1)-1,?_⟩
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_one,h,k,finish]

theorem Path.carry (w : Path K Z) (z : Supported K Z S) (s : Whole (start (Z 0))) :
    Integral K Z := by
  intro i j
  induction i with
  | zero =>
    obtain ⟨a,b⟩ := z _ j
    exact (factors b a s).symm
  | succ i ih =>
    obtain ⟨x,y⟩ := ih (by omega)
    obtain ⟨a,b⟩ := z _ j
    have v : Whole (start (Z (i+1))) := by rw [w.step i j];exact next_whole x y
    exact (factors b a v).symm

#print axioms Path.change
#print axioms Path.fixed
#print axioms next_whole
#print axioms Path.carry
end
end SigmaIntegralPaths

/-! Every integral coordinate obtained from prime samples is primitive. Express the conserved coefficient as the same product of nonzero integer leading coefficients at every row. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}

variable {L : ℤ}

def Models (F : ℤ[X]) (P : ℚ[X]) := F.map (Int.castRingHom ℚ)=P

lemma Models.one (w : Models F P) : Represents F 1 P := by
  simpa [Represents,Models] using w

lemma Models.degree (w : Models F P) : F.natDegree=P.natDegree :=
  w.one.deg (by decide)

lemma Models.lc (w : Models F P) : P.leadingCoeff=(F.leadingCoeff:ℚ) := by
  rw [←w,leadingCoeff_map_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective]
  rfl

lemma Models.primitive (w : Models F P) (s : PrimeSamples P S) : F.IsPrimitive := by
  have a : F.content∣1 := by simpa using s.content w.one
  intro d v
  exact isUnit_of_dvd_one ((dvd_content_iff_C_dvd.mpr v).trans a)

structure IntegralRow (f : Frame) (L : ℤ) (F G : ℤ[X]) : Prop where
  base : Models F f.1
  cofactor : Models G f.2
  first : F.IsPrimitive
  second : G.IsPrimitive
  product : G.leadingCoeff*F.leadingCoeff^2=L

def IntegralPath (K : ℕ) (Z : ℕ → Frame) (L : ℤ) :=
  ∀ i≤ K,∃ F G,IntegralRow (Z i) L F G

theorem Path.integral (w : Path K Z) (z : Supported K Z S) (s : Whole (start (Z 0)))
    (e : (start (Z 0)).leadingCoeff=(L:ℚ)) : IntegralPath K Z L := by
  intro i j
  obtain ⟨⟨F,x⟩,⟨G,y⟩⟩ := w.carry z s i j
  obtain ⟨a,b⟩ := z i j
  refine ⟨F,G,x,y,Models.primitive x a,Models.primitive y b,?_⟩
  have k := (w.fixed j).trans e
  rw [start,leadingCoeff_mul,leadingCoeff_pow,Models.lc x,Models.lc y] at k
  exact_mod_cast k

#print axioms Models.one
#print axioms Models.degree
#print axioms Models.lc
#print axioms Models.primitive
#print axioms Path.integral
end
end SigmaIntegralPaths

/-! For a path of fixed positive degree collect the prime samples at all positions. Only the first state needs a range bound. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}

structure Family (d K : ℕ) (Z : ℕ → Frame) : Prop extends Path K Z where
  degree_eq : ∀ i≤ K,total (Z i)=d

def Realized (N K : ℕ) (Z : ℕ → Frame) (S : Finset ℕ) :=
  ∀ t∈S,t≤ N^2 ∧ ∀ i≤ K,∃ q a : ℕ,Row N q a ∧ Record (Z i) t q a

lemma initial (w : Realized N K Z S) (j : t∈S) :
    t≤ N^2 ∧ ∃ x : ℕ,(start (Z 0)).eval (t:ℚ)=x ∧ x≤ N^5 := by
  obtain ⟨e,b⟩ := w t j
  obtain ⟨q,a,z,p,r⟩ := b 0 (Nat.zero_le _)
  exact ⟨e,_,by simp only [start,eval_mul,eval_pow,p,r,Nat.cast_mul,Nat.cast_pow],z.size⟩

lemma Family.degree_start (w : Family d K Z) : (start (Z 0)).natDegree=d := by
  obtain ⟨a,b⟩ := w.active 0 (Nat.zero_le _)
  exact (degree a b).trans (w.degree_eq 0 (Nat.zero_le _))

lemma support (w : Family d K Z) (a : Realized N K Z S) (c : d≤ T.card)
    (k : Kept (start (Z 0)) S T u v) :
    Supported K (fun i => adjust u v (Z i)) T := by
  intro i j
  obtain ⟨x,y⟩ := w.active i j
  have b := w.degree_eq i j
  unfold total at b
  simp only [adjust,PrimeSamples,within_deg _ _ k.pos,within_eval]
  refine ⟨⟨x,by omega,?_⟩,y,by omega,?_⟩
  · intro t l
    obtain ⟨q,_,r,e,_⟩ := (a _ (k.from_set t l)).2 i j
    exact ⟨q,r.primeQ,e⟩
  intro t l
  obtain ⟨_,p,r,_,e⟩ := (a _ (k.from_set t l)).2 i j
  exact ⟨p,r.primeA,e⟩

theorem integral_path (w : Family d K Z) (a : Realized N K Z S) (c : d≤ T.card)
    (k : Kept (start (Z 0)) S T u v)
    (l : (within (start (Z 0)) u v).leadingCoeff=(L:ℚ)) :
    IntegralPath K (fun i => adjust u v (Z i)) L :=
  (w.change u k.pos).integral (support w a c k)
    (by rw [adjust_start];exact k.integral) (by rw [adjust_start];exact l)

#print axioms initial
#print axioms Family.degree_start
#print axioms support
#print axioms integral_path
end
end SigmaIntegralPaths

/-! Bound the common nonzero integral leading coefficient in terms of all retained inputs, independently of the path length. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}

def Admits (K : ℕ) (Z : ℕ → Frame) (L : ℤ) :=
  ∃ u v : ℕ,0< v ∧ IntegralPath K (fun i => adjust u v (Z i)) L

theorem weight (p : 0< d) (w : Family d K Z) (a : Realized N K Z S)
    (c : 2^d≤ T.card) (k : Kept (start (Z 0)) S T u v) :
    ∃ L : ℤ,L≠0 ∧ L.natAbs*T.card^d≤ SigmaLattice.cost d*N^5 ∧ Admits K Z L := by
  obtain ⟨F,e⟩ := k.integral
  have m : Models F (within (start (Z 0)) u v) := e
  have g := m.degree
  rw [within_deg _ _ k.pos,w.degree_start] at g
  have h : SigmaLattice.RangeBound F T 1 (N^5) := by
    intro i j
    obtain ⟨_,x,r,b⟩ := initial a (k.from_set i j)
    have y : (within (start (Z 0)) u v).eval (i:ℚ)=((x:ℤ):ℚ) := by
      rw [within_eval,r,Int.cast_natCast]
    rw [m.one.eval y,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,one_mul,one_mul]
    exact b
  have o := SigmaLattice.volume g c h
  rw [one_mul] at o
  have b : d≤ T.card := (Nat.lt_two_pow_self (n:=d)).le.trans c
  refine ⟨F.leadingCoeff,?_,o,u,v,k.pos,integral_path w a b k m.lc⟩
  exact leadingCoeff_ne_zero.mpr (by intro r;rw [r,natDegree_zero] at g;omega)

lemma original {A : ℕ} (w : A*T.card^d≤ SigmaLattice.cost d*N^5)
    (s : S.card^(d*(2*h))≤ N*T.card^(d*(2*h))) (z : SigmaLattice.cost d^(2*h)≤ N) :
    (A*S.card^d)^h≤ N^(5*h+1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,mul_comm h 2,mul_pow,←pow_mul]
  apply (Nat.mul_le_mul_left _ s).trans
  rw [mul_left_comm, pow_mul T.card,←mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ z)).trans
  rw [←pow_mul,←pow_succ',←pow_succ',←pow_mul]
  exact le_of_eq (congrArg (fun t : ℕ => N^t) (by omega))

#print axioms weight
#print axioms original
end
end SigmaIntegralPaths

/-! The change of input and leading coefficient bound are uniform in the entire path, even when its length and coefficients vary with the scale. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}

theorem uniform (d h : ℕ) (p : 0< d) (l : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ K Z,Family d K Z → ∀ S : Finset ℕ,Realized N K Z S →
      S.card^(d*(2*h))≤ N*(2^d)^(d*(2*h)) ∨
      ∃ L : ℤ,L≠0 ∧ (L.natAbs*S.card^d)^h≤ N^(5*h+1) ∧ Admits K Z L := by
  filter_upwards [keep d (d*(2*h)) p (by positivity),
    eventually_ge_atTop (SigmaLattice.cost d^(2*h)),eventually_ge_atTop 1] with N c w n
  intro K Z y S a
  by_cases s : S.card^(d*(2*h))≤ N*(2^d)^(d*(2*h))
  · exact .inl s
  right
  have j : d< S.card := by
    by_contra! e
    exact s ((Nat.pow_le_pow_left (e.trans (Nat.lt_two_pow_self (n:=d)).le) _).trans
      (Nat.le_mul_of_pos_left _ n))
  have v (t) (r : t∈S) : t≤ N^2 ∧ IntegralAt (start (Z 0)) t := by
    obtain ⟨b,x,g,_⟩ := initial a r
    exact ⟨b,x,by simpa using g⟩
  obtain ⟨T,u,t,z,b⟩ := c _ y.degree_start S j v
  have i : 2^d≤ T.card := by
    by_contra! o
    exact s (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left o.le _)))
  obtain ⟨L,k,x,r⟩ := weight p y a i z
  exact ⟨L,k,original x b w,r⟩

#print axioms uniform
end
end SigmaIntegralPaths

/-! A fifth-degree path with more than N to the power 1−1/h samples admits an integral description with leading coefficient smaller than N to the power 6/h. In degree four the extra power of N is explicit. -/

namespace SigmaIntegralPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}

def Pool (N h d : ℕ) (S : Finset ℕ) := S.card^(d*(2*h))≤ N*(2^d)^(d*(2*h))

lemma sparse (u : 2≤ h) (p : 1≤ d) (n : (2^d)^(d*(2*h))≤ N) (s : Pool N h d S) :
    S.card^h≤ N^(h-1) := by
  have e : 0< N := lt_of_lt_of_le (by positivity) n
  apply (Nat.pow_le_pow_iff_left (show 2*d≠0 by omega)).mp
  rw [←pow_mul,←pow_mul,show h*(2*d)=d*(2*h) by ring]
  apply (s.trans (Nat.mul_le_mul_left N n)).trans
  rw [←sq]
  exact Nat.pow_le_pow_right e (by
    have := Nat.mul_le_mul_right (2*d) (show 1≤ h-1 by omega)
    omega)

theorem dense (d h : ℕ) (p : 4≤ d) (g : d≤5) (b : 2≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ K Z,Family d K Z → ∀ S : Finset ℕ,Realized N K Z S →
      N^(h-1)< S.card^h →
      ∃ L : ℤ,L≠0 ∧ L.natAbs^h< N^((5-d)*h+d+1) ∧ Admits K Z L := by
  filter_upwards [uniform d h (by omega) (by omega),eventually_ge_atTop ((2^d)^(d*(2*h)))]
    with N y n
  intro K Z w S v x
  have e : 0< N := lt_of_lt_of_le (by positivity) n
  obtain a|⟨L,l,t,z⟩ := y K Z w S v
  · exact (not_le.mpr x (sparse b (by omega : 1≤ d) n a)).elim
  refine ⟨L,l,?_,z⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (N^((h-1)*d)))
  rw [←pow_add,show (5-d)*h+d+1+(h-1)*d=5*h+1 by interval_cases d <;> omega]
  rw [mul_pow,←pow_mul S.card,mul_comm d h,pow_mul S.card] at t
  rw [pow_mul N]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    ((Nat.pow_lt_pow_iff_left (show d≠0 by omega)).mpr x)
    (pow_pos (Int.natAbs_pos.mpr l) _)) t

#print axioms sparse
#print axioms dense
end
end SigmaIntegralPaths
