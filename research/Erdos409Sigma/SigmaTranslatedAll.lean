import SigmaSafeSamplesAll

/-! A positive integral factorization of a prime times a prime square is unique in the range of interest. We include the short proofs from SigmaCurve and SigmaRays to keep the dependency chain independent of any Diophantine inputs. -/

namespace SigmaTranslated
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}

lemma forced_nat {q a x b : ℕ} (p : q.Prime) (r : a.Prime) (l : 1 < x)
    (m : 1 < b) (w : b*x^2=a*q^2) : x=q ∧ b=a := by
  obtain ⟨s,g,h⟩ := Nat.exists_prime_and_dvd l.ne'
  have v : s^2 ∣ a*q^2 := w ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) b
  have e : s ∣ q := by
    have d := (g.dvd_mul.mp (dvd_trans (dvd_pow_self s (by decide : 2≠0)) v))
    rcases d with k|k
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq g r).mp k
      rw [pow_two s] at v
      exact g.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left g.pos v)
    · exact g.dvd_of_dvd_pow k
  obtain rfl := (Nat.prime_dvd_prime_iff_eq g p).mp e
  obtain ⟨j,rfl⟩ := h
  rw [mul_pow,mul_comm (s^2),←mul_assoc] at w
  have z := Nat.eq_of_mul_eq_mul_right (pow_pos g.pos 2) w
  have t : b=a := ((Nat.dvd_prime r).mp ⟨j^2,z.symm⟩).resolve_left m.ne'
  subst b
  rw [mul_assoc] at w
  have u := Nat.eq_of_mul_eq_mul_left r.pos w
  exact ⟨(pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2≠0)).mp
    (by rw [mul_pow,mul_comm (s^2)];exact u),rfl⟩
lemma forced {a r : ℕ} {x p : ℤ} (g : r.Prime) (f : a.Prime)
    (l : 1< x) (m : 1< p) (e : p*x^2=a*(r:ℤ)^2) : x=r ∧ p=a := by
  have w : p.toNat*x.toNat^2=a*r^2 := by
    have v : ((p.toNat:ℤ))*(x.toNat:ℤ)^2=a*(r:ℤ)^2 := by
      rw [Int.toNat_of_nonneg (by omega : 0≤ p),Int.toNat_of_nonneg (by omega : 0≤ x)]
      exact e
    exact_mod_cast v
  obtain ⟨u,v⟩ := forced_nat g f (by omega : 1< x.toNat) (by omega) w
  omega


def Match (f g : Frame) (w : ℤ) (t : ℕ) :=
  f.1.eval (w:ℚ)=g.1.eval (t:ℚ) ∧ f.2.eval (w:ℚ)=g.2.eval (t:ℚ)

lemma match_start (m : Models F f.1) (n : Models G f.2) (e : Record g t q a) (d : Row N q a)
    (l : 1< f.1.eval (z:ℚ)) (r : 1< f.2.eval (z:ℚ))
    (s : (start f).eval (z:ℚ)=(start g).eval (t:ℚ)) : Match f g z t := by
  rw [SigmaLocalShape.at_int m] at l
  rw [SigmaLocalShape.at_int n] at r
  simp only [start,eval_mul,eval_pow,SigmaLocalShape.at_int m,SigmaLocalShape.at_int n,e.1,e.2] at s
  have k := forced (x:=F.eval z) (p:=G.eval z) d.primeQ d.primeA
    (by exact_mod_cast l) (by exact_mod_cast r) (by exact_mod_cast s)
  simp only [Match,e.1,e.2,SigmaLocalShape.at_int m,SigmaLocalShape.at_int n,k.1,k.2,
    Int.cast_natCast,and_self]

#print axioms forced_nat
#print axioms forced
#print axioms match_start
end
end SigmaTranslated

/-! Track matching coordinate values along an arbitrary interval in the safe prefix. The second copy follows the original sample, so no prime assumptions are needed at translated inputs. -/

namespace SigmaTranslated
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

namespace Match

lemma forward (r : Match (Z i) (Z j) ((t:ℤ)+z) t)
    (w : SigmaLocalShape.Chain K B Z L) (p : Sample N K Z t) (s : Safe Z H t R)
    (h : H≤ K) (a : i< H) (b : j< K) (y : z.natAbs≤ R) :
    Match (Z (i+1)) (Z (j+1)) ((t:ℤ)+z) t := by
  have e := Nat.lt_of_lt_of_le a h
  obtain ⟨F,G,m⟩ := w.integral (i+1) e
  obtain ⟨q,d,f,g⟩ := p (j+1) b
  have n := s (i+1) a z y
  apply match_start m.base m.cofactor g f n.1 n.2
  rw [w.step i e,w.step j b]
  simp only [finish,eval_sub,eval_add,eval_mul,eval_pow,eval_one,r.1,r.2]

lemma segment (r : Match (Z i) (Z j) ((t:ℤ)+z) t)
    (w : SigmaLocalShape.Chain K B Z L) (p : Sample N K Z t) (s : Safe Z H t R)
    (h : H≤ K) (a : i+d≤ H) (b : j+d≤ K) (y : z.natAbs≤ R) :
    Match (Z (i+d)) (Z (j+d)) ((t:ℤ)+z) t := by
  induction d with
  | zero => exact r
  | succ d ih =>
    rw [Nat.add_succ,Nat.add_succ]
    exact (ih (by omega) (by omega)).forward w p s h (by omega) (by omega) y

end Match

#print axioms Match.forward
#print axioms Match.segment
end
end SigmaTranslated

/-! One polynomial return translates a matching state at every multiple of its length until the sample or the safe interval runs out. -/

namespace SigmaTranslated
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

theorem repeat_segment (w : SigmaLocalShape.Chain K B Z L)
    (p : Sample N K Z t) (s : Safe Z H t R)
    (h : H≤ K) (a : i+d≤ H) (c : Return (Z i) (Z (i+d)) z)
    (b : i+n*d≤ K) (l : n*z.natAbs≤ R) :
    Match (Z i) (Z (i+n*d)) ((t:ℤ)+n*z) t := by
  induction n with
  | zero => simp [Match]
  | succ n ih =>
    rw [Nat.succ_mul,←add_assoc] at b ⊢
    rw [Nat.succ_mul] at l
    have e := (ih (by omega) (by omega)).segment w p s h a b
      (by rw [Int.natAbs_mul,Int.natAbs_natCast];omega)
    have u := c ((t:ℤ)+n*z)
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact ⟨u.1.symm.trans e.1,u.2.symm.trans e.2⟩

lemma grow (w : Regular K Z) (p : Sample N K Z t) (l : i< K) :
    (start (Z i)).eval (t:ℚ)<(start (Z (i+1))).eval (t:ℚ) := by
  obtain ⟨q,a,r,e⟩ := p i l.le
  rw [w.step i l]
  simp only [start,finish,eval_sub,eval_add,eval_mul,eval_pow,eval_one,e.1,e.2]
  have k : 0<(q:ℚ) := by exact_mod_cast r.primeQ.pos
  have j : 0<(a:ℚ) := by exact_mod_cast r.primeA.pos
  nlinarith [mul_pos j k]

lemma nonzero (w : Regular K Z) (p : Sample N K Z t) (l : i< j) (m : j≤ K)
    (c : Return (Z i) (Z j) z) : z≠0 := by
  rintro rfl
  have a : (start (Z i)).eval (t:ℚ)<(start (Z j)).eval (t:ℚ) := by
    clear c
    induction j,l using Nat.le_induction with
    | base => exact grow w p m
    | succ j l ih => exact (ih (by omega)).trans (grow w p m)
  have e := c t
  simp only [add_zero,Int.cast_natCast] at e
  simp only [start,eval_mul,eval_pow,e.1,e.2,lt_self_iff_false] at a

#print axioms repeat_segment
#print axioms grow
#print axioms nonzero
end
end SigmaTranslated

/-! For a nonzero signed step use the modulus one more than its absolute value. The step is then plus or minus one modulo the modulus. -/

namespace SigmaTranslated
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

lemma modulus (c : ℤ) (p : 0< D) :
    ∃ m≤ D,((D:ℤ)+1)∣(c-m) := by
  have g : (D:ℤ)+1≠0 := by omega
  have a := Int.emod_nonneg c g
  have b := Int.emod_lt c g
  have w := Int.emod_add_mul_ediv c ((D:ℤ)+1)
  refine ⟨(c%((D:ℤ)+1)).toNat,by omega,c/((D:ℤ)+1),?_⟩
  omega

lemma divisor (x : ℤ) (y : s≠0) :
    ∃ m≤ s.natAbs,((s.natAbs:ℤ)+1)∣(x+m*s) := by
  rcases lt_or_gt_of_ne y with p|p
  · obtain ⟨m,a,u,h⟩ := modulus (-x) (Int.natAbs_pos.mpr y)
    refine ⟨m,a,-(m:ℤ)-u,?_⟩
    rw [Int.natCast_natAbs,abs_of_neg p] at h ⊢
    linear_combination -h
  obtain ⟨m,a,u,h⟩ := modulus x (Int.natAbs_pos.mpr y)
  refine ⟨m,a,(m:ℤ)+u,?_⟩
  rw [Int.natCast_natAbs,abs_of_pos p] at h ⊢
  linear_combination h

lemma cannot (x : ℤ) (y : s≠0) (p : s.natAbs+1≤ N)
    (l : ∀ m≤ s.natAbs,∃ q : ℕ,q.Prime ∧ N< q ∧ x+m*s=q) : False := by
  obtain ⟨m,g,e⟩ := divisor x y
  obtain ⟨q,r,h,v⟩ := l m g
  rw [v] at e
  have d : s.natAbs+1∣q := by exact_mod_cast e
  have u := (Nat.dvd_prime r).mp d
  have t := Int.natAbs_pos.mpr y
  omega

#print axioms modulus
#print axioms divisor
#print axioms cannot
end
end SigmaTranslated

/-! A match transfers primality to either coordinate of the translated pair. Specialize to the linear one to read off a signed arithmetic progression. -/

namespace SigmaTranslated
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

lemma line_value (r : Match (Z i) (Z j) ((t:ℤ)+m*z) t)
    (h : Good (Z i)) (a : Sample N K Z t) (b : j≤ K) (w : Models F (axis (Z i))) :
    ∃ q : ℕ,q.Prime ∧ N< q ∧ F.eval (t:ℤ)+m*(F.leadingCoeff*z)=q := by
  obtain ⟨q,p,y,k⟩ := a j b
  have e : ∃ u : ℕ,u.Prime ∧ N< u ∧
      (axis (Z i)).eval (((t:ℤ)+m*z:ℤ):ℚ)=(u:ℚ) := by
    rcases h.pick.2 with e|e
    · rw [e]
      exact ⟨q,y.primeQ,y.lowQ,r.1.trans k.1⟩
    rw [e]
    exact ⟨p,y.primeA,y.lowA,r.2.trans k.2⟩
  obtain ⟨u,g,l,x⟩ := e
  have f := SigmaSmallSteps.affine_value w h.pick.1
  have c := (SigmaLocalShape.at_int w t).symm.trans (f t)
  rw [f] at x
  refine ⟨u,g,l,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast at c x ⊢
  linear_combination c+x

lemma impossible (w : SigmaLocalShape.Chain K B Z L)
    (p : Sample N K Z t) (s : Safe Z H t R) (h : H≤ K)
    (a : i+d≤ H) (l : 0< d) (c : Return (Z i) (Z (i+d)) z)
    (g : B*z.natAbs≤ M) (v : M+1≤ N) (b : i+M*d≤ K) (y : M*z.natAbs≤ R) : False := by
  have j : i≤ K := by omega
  have r := nonzero w.toRegular p (show i< i+d by omega) (a.trans h) c
  obtain ⟨F,z₀,x⟩ := w.axis_model j
  have u := mul_ne_zero (ne_zero_of_dvd_ne_zero w.nz x) r
  have e : (F.leadingCoeff*z).natAbs≤ M := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul_right _ ((Int.natAbs_le_of_dvd_ne_zero x w.nz).trans w.height)).trans g
  apply cannot (F.eval (t:ℤ)) u ((Nat.succ_le_succ e).trans v)
  intro m k
  have o := k.trans e
  have f := (Nat.add_le_add_left (Nat.mul_le_mul_right d o) i).trans b
  exact line_value (repeat_segment w p s h a c f ((Nat.mul_le_mul_right _ o).trans y))
    (w.good i j) p f z₀

#print axioms line_value
#print axioms impossible
end
end SigmaTranslated

/-! Use the first repeated row and a uniform radius to exclude a sample on any sufficiently long integral path with that radius of positivity. -/

namespace SigmaTranslated
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

lemma plus (u : 2≤ B) (h : i≤ n) : B^i+B^n≤ B^(n+1) := by
  have q := Nat.pow_le_pow_right (show 0< B by omega) h
  rw [pow_succ']
  exact (show B^i+B^n≤2*B^n by omega).trans (Nat.mul_le_mul_right _ u)

theorem exclusion (w : SigmaLocalShape.Chain K B Z L)
    (e : B^130≤ K) (o : B^68≤ N)
    (p : Sample N K Z t) (s : Safe Z (B^62) t (B^140)) : False := by
  have n := w.two
  have g : 0< B := by omega
  have h : B^62≤ K := (Nat.pow_le_pow_right g (by decide : 62≤130)).trans e
  obtain ⟨i,j,l,u,z,b,c⟩ := SigmaLocalShape.returns w h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  apply impossible (M:=B^67) w p s h u (by omega) c
  · exact (Nat.mul_le_mul_left B b).trans_eq (pow_succ' B 66).symm
  · have a := plus n (by decide : 0≤67)
    rw [pow_zero,add_comm] at a
    exact a.trans o
  · apply le_trans _ e
    have a : d≤ B^62 := by omega
    apply (Nat.add_le_add (show i≤ B^62 by omega) (Nat.mul_le_mul_left _ a)).trans
    rw [←pow_add]
    exact plus n (by decide : 62≤67+62)
  apply (Nat.mul_le_mul_left _ b).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right g (by decide)

theorem small (w : SigmaLocalShape.Chain K B Z L)
    (e : B^130≤ K) (o : B^68≤ N)
    (p : ∀ t∈T,Sample N K Z t) : T.card< B^250 := by
  by_contra! g
  have h := w.two
  have l := (Nat.pow_le_pow_right (show 0< B by omega) (by decide : 62≤130)).trans e
  obtain ⟨t,_,a,b⟩ := SigmaSafeSamples.simultaneous w.toRegular h l p g
  exact exclusion w e o a b

#print axioms plus
#print axioms exclusion
#print axioms small
end
end SigmaTranslated
