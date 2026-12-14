import Mathlib

/-! Classify the samples by the gcd of their distance from a chosen node with a common denominator. A divided difference multiplied by this gcd is still integral at every retained node. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

def Values (F : ℤ[X]) (D : ℕ) (S : Finset ℕ) :=
  ∀ t∈S,(D:ℤ)∣F.eval (t:ℤ)

def tag (D q t : ℕ) := Int.gcd (D:ℤ) ((t:ℤ)-q)

lemma tag_mem (p : 0< D) (q t : ℕ) : tag D q t∈D.divisors :=
  Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _),p.ne'⟩

lemma select (p : 0< D) (q : ℕ) (S : Finset ℕ) :
    ∃ v∈D.divisors,∃ U⊆S,S.card≤ U.card*D.divisors.card ∧ ∀ t∈U,tag D q t=v := by
  obtain ⟨v,j,l⟩ := exists_max_image D.divisors
    (fun k => (S.filter (fun i => tag D q i=k)).card) ⟨_,tag_mem p q q⟩
  exact ⟨v,j,_,filter_subset _ _,card_le_mul_card_image_of_maps_to
    (f:=tag D q) (fun t _ => tag_mem p q t) _ l,fun t y => (mem_filter.mp y).2⟩

lemma scale_gcd (w : (D:ℤ)∣x*y) : (D:ℤ)∣(Int.gcd (D:ℤ) x:ℤ)*y := by
  rw [Int.gcd_eq_gcd_ab,add_mul,mul_assoc,mul_right_comm x]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left w _)

lemma divided (h : Values F D S) (j : q∈S)
    (e : F-C (F.eval (q:ℤ))=(X-C (q:ℤ))*G)
    (s : U⊆S) (u : ∀ t∈U,tag D q t=v) : Values (C (v:ℤ)*G) D U := by
  intro t k
  have w := congrArg (eval (t:ℤ)) e
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at w
  rw [eval_mul,eval_C,←u _ k]
  apply scale_gcd
  rw [←w]
  exact dvd_sub (h t (s k)) (h q j)

#print axioms tag_mem
#print axioms select
#print axioms scale_gcd
#print axioms divided
end
end SigmaLattice

/-! A modulus works for a set if all its samples are congruent and every substitution along that progression clears the denominator coefficient by coefficient. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

def line (c v : ℕ) : ℤ[X] := C (c:ℤ)+C (v:ℤ)*X

def Common (v : ℕ) (S : Finset ℕ) :=
  ∀ t∈S,∀ q∈S,(v:ℤ)∣(t:ℤ)-q

def Aligned (F : ℤ[X]) (D : ℕ) (S : Finset ℕ) :=
  ∃ v : ℕ,0< v ∧ Common v S ∧
    ∀ q∈S,∀ k : ℕ,v∣k → C (D:ℤ)∣F.comp (line q k)

lemma Common.restrict (h : Common v S) (s : U⊆S) : Common v U :=
  fun i j t e => h i (s j) t (s e)

lemma common_tag (w : ∀ t∈T,tag D q t=v) :
    ∀ t∈T,(v:ℤ)∣(t:ℤ)-q := by
  intro t y
  rw [←w t y]
  exact Int.gcd_dvd_right _ _

lemma join (a : Common u T) (b : ∀ t∈T,(v:ℤ)∣(t:ℤ)-q) :
    Common (u.lcm v) T := by
  intro t i s j
  apply Int.natCast_dvd.mpr
  apply Nat.lcm_dvd (Int.natCast_dvd.mp (a _ i _ j))
  exact Int.natCast_dvd.mp (by
    rw [show (t:ℤ)-s=(t-q:ℤ)-(s-q:ℤ) by ring]
    exact dvd_sub (b _ i) (b _ j))

lemma line_dvd (h : (v:ℤ)∣(t:ℤ)-q) (w : v∣k) :
    C (v:ℤ)∣line t k-C (q:ℤ) := by
  rw [line,add_sub_right_comm,←map_sub]
  exact dvd_add (map_dvd C h) (dvd_mul_of_dvd_left (map_dvd C (Int.natCast_dvd_natCast.mpr w)) _)

lemma restore (h : (D:ℤ)∣F.eval (q:ℤ)) (e : F-C (F.eval (q:ℤ))=(X-C (q:ℤ))*G)
    (a : (v:ℤ)∣(t:ℤ)-q) (b : v∣k) (j : C (D:ℤ)∣(C (v:ℤ)*G).comp (line t k)) :
    C (D:ℤ)∣F.comp (line t k) := by
  rw [mul_comp,C_comp] at j
  have p := congrArg (fun P : ℤ[X] => P.comp (line t k)) e
  simp only [sub_comp,C_comp,mul_comp,X_comp] at p
  rw [sub_eq_iff_eq_add.mp p]
  exact dvd_add (j.trans (mul_dvd_mul_right (line_dvd a b) _)) (map_dvd C h)

#print axioms Common.restrict
#print axioms common_tag
#print axioms join
#print axioms line_dvd
#print axioms restore
end
end SigmaLattice

/-! A subset of relative size at least one over the divisor count to the power of the degree admits a common integral substitution. No coefficient bound is needed. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

lemma empty (F : ℤ[X]) (D : ℕ) : Aligned F D ∅ :=
  ⟨1,by decide,by simp [Common],by simp⟩

lemma lower (h : F.natDegree≤ d+1) (e : F-C a=(X-C b)*G) : G.natDegree≤ d := by
  by_cases z : G=0
  · simp [z]
  have k := natDegree_sub_le F (C a)
  rw [e,natDegree_mul (X_sub_C_ne_zero _) z,natDegree_X_sub_C,natDegree_C] at k
  omega

theorem extract (p : 0< D) (h : F.natDegree≤ d) (w : Values F D S) :
    ∃ U⊆S,S.card≤ U.card*D.divisors.card^d ∧ Aligned F D U := by
  induction d generalizing F S with
  | zero =>
    refine ⟨S,Subset.rfl,by simp,1,by decide,by simp [Common],?_⟩
    intro q a k _
    have y := w q a
    have f := eq_C_of_natDegree_le_zero h
    rw [f,eval_C] at y
    rw [f,C_comp]
    exact map_dvd C y
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with e|⟨q,j⟩
    · subst S
      exact ⟨∅,Subset.rfl,by simp,empty _ _⟩
    obtain ⟨G,g⟩ := X_sub_C_dvd_sub_C_eval (p:=F) (a:=(q:ℤ))
    obtain ⟨v,b,T,s,c,a⟩ := select p q S
    have r := Nat.pos_of_mem_divisors b
    obtain ⟨U,y,n,l,z,x,t⟩ := ih ((natDegree_C_mul_le (v:ℤ) G).trans (lower h g))
      (divided w j g s a)
    have i := fun u (k : u∈U) => common_tag a u (y k)
    refine ⟨U,y.trans s,c.trans ?_,l.lcm v,Nat.lcm_pos z r,join x i,?_⟩
    · rw [pow_succ,←mul_assoc]
      exact Nat.mul_le_mul_right _ n
    intro u e k o
    exact restore (w q j) g (i u e) ((Nat.dvd_lcm_right _ _).trans o)
      (t _ e k ((Nat.dvd_lcm_left _ _).trans o))

#print axioms empty
#print axioms lower
#print axioms extract
end
end SigmaLattice

/-! At least half the samples are separated from the least sample by half the cardinality, rounded down. A divided difference retains the leading coefficient and reduces the degree by one. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

def RangeBound (F : ℤ[X]) (S : Finset ℕ) (M H : ℕ) :=
  ∀ t∈S,M*(F.eval (t:ℤ)).natAbs≤ H

lemma half (h : 2≤ S.card) : ∃ q∈S,∃ T⊆S,S.card≤2*T.card ∧
    S.card≤3*(S.card/2) ∧ ∀ t∈T,S.card/2≤((t:ℤ)-q).natAbs := by
  have s := card_pos.mp (show 0< S.card by omega)
  let q := S.min' s
  let P := fun t => q+S.card/2≤ t
  have a : S.filter (fun t => ¬P t)⊆Ico q (q+S.card/2) := by
    intro t k
    obtain ⟨y,e⟩ := mem_filter.mp k
    exact mem_Ico.mpr ⟨min'_le _ _ y,lt_of_not_ge e⟩
  have b := card_le_card a
  rw [Nat.card_Ico] at b
  have c := card_filter_add_card_filter_not (s:=S) P
  refine ⟨q,min'_mem _ _,S.filter P,filter_subset _ _,by omega,by omega,?_⟩
  intro t k
  have l : q+S.card/2≤ t := (mem_filter.mp k).2
  omega

lemma degrees (h : F.natDegree=d+1) (e : F-C a=(X-C b)*G) :
    G.natDegree=d ∧ G.leadingCoeff=F.leadingCoeff := by
  have k : G≠0 := by
    intro z
    rw [z,mul_zero] at e
    rw [sub_eq_zero.mp e,natDegree_C] at h
    omega
  have w := congrArg natDegree e
  rw [natDegree_sub_C,natDegree_mul (X_sub_C_ne_zero _) k,natDegree_X_sub_C] at w
  have x := congrArg leadingCoeff e
  rw [leadingCoeff_sub_of_degree_lt
    (degree_lt_degree (by rw [natDegree_C,h];omega)),leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul] at x
  exact ⟨by omega,x.symm⟩

lemma RangeBound.divide (h : RangeBound F S M H) (i : q∈S)
    (e : F-C (F.eval (q:ℤ))=(X-C (q:ℤ))*G)
    (p : T⊆S) (x : ∀ t∈T,n≤((t:ℤ)-q).natAbs) : RangeBound G T (M*n) (2*H) := by
  intro t k
  have g := congrArg (eval (t:ℤ)) e
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at g
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left M (Nat.mul_le_mul_right _ (x t k))).trans
  rw [←Int.natAbs_mul,←g,two_mul]
  apply (Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)).trans
  rw [mul_add]
  exact Nat.add_le_add (h _ (p k)) (h _ i)

#print axioms half
#print axioms degrees
#print axioms RangeBound.divide
end
end SigmaLattice

/-! A range bound for an integral polynomial on an arbitrary set of nonnegative integer nodes. The leading coefficient is retained explicitly. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

def cost : ℕ → ℕ
  | 0 => 1
  | d+1 => 6*2^d*cost d

theorem volume (h : F.natDegree=d) (s : 2^d≤ S.card) (w : RangeBound F S M H) :
    M*F.leadingCoeff.natAbs*S.card^d≤ cost d*H := by
  induction d generalizing F S M H with
  | zero =>
    obtain ⟨q,j⟩ := card_pos.mp (by rw [pow_zero] at s;omega : 0< S.card)
    have y := w _ j
    rw [eq_C_of_natDegree_eq_zero h,eval_C] at y
    simpa only [leadingCoeff,h,pow_zero,mul_one,cost,one_mul] using y
  | succ d ih =>
    have z : 2≤ S.card := (Nat.le_self_pow (by omega : d+1≠0) _).trans s
    obtain ⟨q,j,T,p,k,u,x⟩ := half z
    obtain ⟨G,g⟩ := X_sub_C_dvd_sub_C_eval (p:=F) (a:=(q:ℤ))
    obtain ⟨e,t⟩ := degrees h g
    have b : 2^d≤ T.card := by rw [pow_succ] at s;omega
    have a := ih e b (w.divide j g p x)
    rw [t] at a
    calc
      _ = M*F.leadingCoeff.natAbs*(S.card^d*S.card) := by rw [pow_succ]
      _ ≤ M*F.leadingCoeff.natAbs*((2*T.card)^d*(3*(S.card/2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left k d) u)
      _ = 3*2^d*(M*(S.card/2)*F.leadingCoeff.natAbs*T.card^d) := by rw [mul_pow];ring
      _ ≤ 3*2^d*(cost d*(2*H)) := Nat.mul_le_mul_left _ a
      _ = _ := by rw [cost];ring

#print axioms volume
end
end SigmaLattice

/-! Reparametrize by the smallest node and the common step. Neither cardinality nor the degree changes. The resulting polynomial has the prescribed divisor in every coefficient. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

lemma lift (h : Aligned F D S) (s : S.Nonempty) :
    ∃ q v : ℕ,∃ T : Finset ℕ,0< v ∧ T.card=S.card ∧ C (D:ℤ)∣F.comp (line q v) ∧
      ∀ i∈T,q+v*i∈S := by
  obtain ⟨v,p,a,b⟩ := h
  let q := S.min' s
  have j : q∈S := min'_mem _ _
  let f := fun x : ℕ => (x-q)/v
  have z (x : ℕ) (k : x∈S) : q+v*f x=x := by
    have l : q≤ x := min'_le _ _ k
    have d : v∣x-q := Int.natCast_dvd_natCast.mp (by rw [Int.ofNat_sub l];exact a x k q j)
    unfold f
    rw [Nat.mul_div_cancel' d]
    omega
  refine ⟨q,v,S.image f,p,card_image_iff.mpr ?_,b _ j _ dvd_rfl,?_⟩
  · intro x hx y hy xy
    exact (z _ hx).symm.trans ((congrArg (fun t => q+v*t) xy).trans (z _ hy))
  intro i h
  obtain ⟨x,o,rfl⟩ := mem_image.mp h
  rwa [z x o]

lemma line_degree (q : ℕ) (p : 0< v) : (line q v).natDegree=1 := by
  rw [line,natDegree_C_add,natDegree_C_mul_X _ (by omega)]

lemma comp_bound (h : RangeBound F S M H) (w : ∀ i∈T,q+v*i∈S) :
    RangeBound (F.comp (line q v)) T M H := by
  intro i j
  rw [eval_comp,line,eval_add,eval_mul,eval_X,eval_C,eval_C]
  simpa only [Nat.cast_add,Nat.cast_mul] using h _ (w _ j)

lemma divisible_bound (p : 0< D) (z : F≠0) (h : F.natDegree=d) (s : 2^d≤ S.card)
    (a : Aligned F D S) (w : RangeBound F S 1 (D*H)) :
    S.card^d≤ cost d*H := by
  obtain ⟨q,v,T,j,e,b,g⟩ := lift a (card_pos.mp (lt_of_lt_of_le (by positivity) s))
  have r : (F.comp (line q v)).natDegree=d := by
    rw [natDegree_comp,h,line_degree q j,mul_one]
  have x := volume r (by rw [e];exact s) (comp_bound w g)
  rw [e,one_mul,mul_left_comm (cost d)] at x
  have t : F.comp (line q v)≠0 := by
    intro u
    have l := congrArg leadingCoeff u
    rw [leadingCoeff_comp (by rw [line_degree q j];decide),leadingCoeff_zero] at l
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr z) (pow_ne_zero _
      (leadingCoeff_ne_zero.mpr (by intro i;have := line_degree q j;simp [i] at this)))) l
  have y : D∣(F.comp (line q v)).leadingCoeff.natAbs :=
    Int.natCast_dvd.mp ((C_dvd_iff_dvd_coeff _ _).mp b _)
  have k := Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr t)) y
  apply Nat.le_of_mul_le_mul_left _ p
  exact (Nat.mul_le_mul_right _ k).trans x

#print axioms lift
#print axioms line_degree
#print axioms comp_bound
#print axioms divisible_bound
end
end SigmaLattice

/-! For integer values of F/D of size at most H, the d-th power of the number of inputs is bounded by a degree constant times H and a divisor-count factor. Positive degree is the main application. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

def factor (d : ℕ) := (2^d)^d+cost d

theorem bounded (p : 0< D) (z : F≠0) (e : F.natDegree=d) (s : 0< H)
    (a : Values F D S) (w : RangeBound F S 1 (D*H)) :
    S.card^d≤ factor d*H*D.divisors.card^(d*d) := by
  obtain ⟨T,i,l,g⟩ := extract p e.le a
  have y : T.card^d≤ factor d*H := by
    rcases le_or_gt (2^d) T.card with b|b
    · exact (divisible_bound p z e b g (fun u j => w u (i j))).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    exact (Nat.pow_le_pow_left b.le _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ s))
  apply (Nat.pow_le_pow_left l d).trans
  rw [mul_pow,←pow_mul]
  exact Nat.mul_le_mul_right _ y

def Represents (F : ℤ[X]) (D : ℕ) (P : ℚ[X]) :=
  F.map (Int.castRingHom ℚ)=C (D:ℚ)*P

def Samples (P : ℚ[X]) (S : Finset ℕ) (H : ℕ) :=
  ∀ t∈S,∃ x : ℤ,P.eval (t:ℚ)=(x:ℚ) ∧ x.natAbs≤ H

lemma Represents.deg (g : Represents F D P) (p : 0< D) : F.natDegree=P.natDegree := by
  rw [←natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ)
    (by exact Int.cast_injective) F,g,natDegree_C_mul (by positivity)]

lemma Represents.eval (g : Represents F D P) (e : P.eval (t:ℚ)=(x:ℚ)) :
    F.eval (t:ℤ)=(D:ℤ)*x := by
  apply Int.cast_injective (α:=ℚ)
  have l := eval_map_apply (p:=F) (Int.castRingHom ℚ) (t:ℤ)
  rw [g,eval_mul,eval_C] at l
  simpa [e] using l.symm

theorem rational (p : 0< D) (h : Represents F D P) (e : P.natDegree=d)
    (l : 0< d) (s : 0< H) (w : Samples P S H) :
    S.card^d≤ factor d*H*D.divisors.card^(d*d) := by
  have k := (h.deg p).trans e
  apply bounded p (show F≠0 from by intro z;rw [z,natDegree_zero] at k;omega) k s
  · intro t j
    obtain ⟨x,a,_⟩ := w t j
    rw [h.eval a]
    exact dvd_mul_right _ _
  intro t j
  obtain ⟨x,a,i⟩ := w t j
  rw [h.eval a,Int.natAbs_mul,Int.natAbs_natCast,one_mul]
  exact Nat.mul_le_mul_left _ i

#print axioms bounded
#print axioms Represents.deg
#print axioms Represents.eval
#print axioms rational
end
end SigmaLattice

/-! Clear a common denominator by interpolation at d+1 nodes. This standalone version of the interpolation argument also covers arbitrary signed integer outputs. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

def IntegralAt (P : ℚ[X]) (q : ℕ) := ∃ v : ℤ,P.eval (q:ℚ)=(v:ℚ)

def gaps (q : ℕ) (S : Finset ℕ) := ∏ t∈S,((t:ℤ)-q).natAbs

lemma size_gaps (a : q∉S) (l : q≤ N^2) (o : ∀ t∈S,t≤ N^2) :
    0< gaps q S ∧ gaps q S≤ N^(2*S.card) := by
  unfold gaps
  constructor
  · apply prod_pos
    intro t h
    have : t≠q := fun e => a (e ▸ h)
    omega
  rw [pow_mul,← prod_const]
  apply Finset.prod_le_prod
  all_goals
    intro i e
    have := o i e
    omega

lemma gaps_dvd (j : t∈S) (q : ℕ) : ((t:ℤ)-q) ∣ (gaps q S:ℤ) := by
  rw [← Int.natAbs_dvd]
  exact Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun t : ℕ => ((t:ℤ)-q).natAbs) j)

lemma gap_divided (e : P-C (x:ℚ)=(X-C (q:ℚ))*Q)
    (t : ℕ) (j : t∈S) (a : IntegralAt P t) :
    IntegralAt (C ((gaps q S):ℚ)*Q) t := by
  obtain ⟨v,y⟩ := a
  have z := congrArg (eval (t:ℚ)) e
  simp only [eval_sub,y,eval_C,eval_mul,eval_X] at z
  obtain ⟨w,g⟩ := gaps_dvd j q
  have c : (gaps q S:ℚ)=((t:ℚ)-q)*w := by exact_mod_cast g
  refine ⟨w*(v-x),?_⟩
  rw [eval_mul,eval_C,c]
  push_cast
  rw [z]
  ring

lemma prepend (e : P-C (x:ℚ)=(X-C (q:ℚ))*Q) (z : Represents F u (C (v:ℚ)*Q)) :
    Represents (C ((u:ℤ)*v*x)+(X-C (q:ℤ))*F) (u*v) P := by
  unfold Represents
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,map_C,z]
  simp only [Int.coe_castRingHom,Int.cast_natCast,Nat.cast_mul,map_mul]
  rw [show P=C (x:ℚ)+(X-C (q:ℚ))*Q by linear_combination e]
  ring

theorem denominator (d : ℕ) (w : P.natDegree≤ d) (l : d< S.card)
    (a : ∀ t∈S,t≤ N^2 ∧ IntegralAt P t) :
    ∃ v : ℕ,0< v ∧ v≤ N^(d*(d+1)) ∧ ∃ F,Represents F v P := by
  induction d generalizing P S with
  | zero =>
    obtain ⟨q,i⟩ := card_pos.mp l
    obtain ⟨x,e⟩ := (a q i).2
    have j := eq_C_of_natDegree_le_zero w
    rw [j,eval_C] at e
    refine ⟨1,by decide,by simp,C x,?_⟩
    simp [Represents,show P=C (x:ℚ) from j.trans (congrArg C e)]
  | succ d ih =>
    obtain ⟨q,i⟩ := card_pos.mp (Nat.zero_lt_of_lt l)
    obtain ⟨x,u⟩ := (a q i).2
    obtain ⟨Q,e⟩ := X_sub_C_dvd_sub_C_eval (p:=P) (a:=(q:ℚ))
    rw [u] at e
    have z : Q.natDegree≤ d := by
      by_cases h : Q=0
      · simp [h]
      have b := natDegree_sub_le P (C (x:ℚ))
      rw [e,natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C,natDegree_C] at b
      omega
    obtain ⟨T,y,c⟩ := exists_subset_card_eq (show d+1≤(S.erase q).card by
      rw [card_erase_of_mem i];omega)
    have g : T⊆S := y.trans (erase_subset _ _)
    obtain ⟨m,f⟩ := size_gaps (fun h => notMem_erase q S (y h)) (a q i).1
      (fun t j => (a t (g j)).1)
    obtain ⟨v,p,b,F,h⟩ := ih ((natDegree_C_mul_le (gaps q T:ℚ) Q).trans z)
      (show d< T.card by omega)
      (fun t j => ⟨(a t (g j)).1,gap_divided e t j (a t (g j)).2⟩)
    refine ⟨v*gaps q T,Nat.mul_pos p m,?_,_,prepend e h⟩
    rw [c] at f
    exact (Nat.mul_le_mul b f).trans_eq (by rw [←pow_add];congr 1;ring)

#print axioms size_gaps
#print axioms gaps_dvd
#print axioms gap_divided
#print axioms prepend
#print axioms denominator
end
end SigmaLattice

/-! The divisor bound is uniform over all denominators bounded by a fixed power of the scale. The elementary estimate below is credited at its source. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

namespace FactorCounting
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_singleton, pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_empty, pow_zero, one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

end FactorCounting


lemma divisors (k h : ℕ) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ v : ℕ,v≤ N^k → v.divisors.card^h≤ N := by
  obtain ⟨C,_,d⟩ := FactorCounting.exists_card_divisors_pow_le (k:=h*(k+1)) (by
    exact Nat.mul_pos p (Nat.succ_pos _))
  filter_upwards [eventually_ge_atTop C] with N e
  intro v w
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero k)).mp
  rw [←pow_mul,pow_succ' N]
  exact (d _).trans (Nat.mul_le_mul e w)

#print axioms FactorCounting.succ_pow_le
#print axioms FactorCounting.card_divisors_pow_le
#print axioms FactorCounting.card_divisors_pow_le'
#print axioms FactorCounting.exists_card_divisors_pow_le
#print axioms divisors
end
end SigmaLattice

/-! No coefficient height is needed. For any polynomial-size input range the number of integral samples is at most the d-th root of the output bound, up to an arbitrarily small power of the scale. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

lemma budget (d k h : ℕ) (l : 0< d) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ D : ℕ,D≤(N^k)^(d*(d+1)) →
      (factor d*D.divisors.card^(d*d))^h≤ N := by
  filter_upwards [divisors (k*(d*(d+1))) (d*d*(2*h)) (by positivity),
    eventually_ge_atTop ((factor d)^(2*h))] with N j f
  intro D w
  have u := j D (by rw [pow_mul];exact w)
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm h,mul_pow,←pow_mul,sq N]
  exact Nat.mul_le_mul f u

theorem uniform (d k h : ℕ) (l : 0< d) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ P : ℚ[X],P.natDegree=d →
    ∀ H : ℕ,0< H → ∀ S : Finset ℕ,(∀ t∈S,t≤ N^k) → Samples P S H →
    S.card^(d*h)≤ N*H^h := by
  filter_upwards [budget d k h l p,eventually_ge_atTop (d^(d*h))] with N b n
  intro P e H s S a w
  rcases le_or_gt S.card d with i|i
  · exact ((Nat.pow_le_pow_left i _).trans n).trans (Nat.le_mul_of_pos_right _ (pow_pos s _))
  have f (t) (j : t∈S) : t≤(N^k)^2 ∧ IntegralAt P t := by
    obtain ⟨x,z,_⟩ := w _ j
    exact ⟨(a _ j).trans (Nat.le_self_pow (by decide : 2≠0) _),x,z⟩
  obtain ⟨D,v,c,F,g⟩ := denominator d e.le i f
  have y := rational v g e l s w
  rw [mul_right_comm] at y
  rw [pow_mul]
  apply (Nat.pow_le_pow_left y h).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (b D c)

#print axioms budget
#print axioms uniform
end
end SigmaLattice

/-! The same conclusion holds in any translated output interval. Its center may be chosen independently of all size parameters. -/

namespace SigmaLattice
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {N B M K d h n t i j q r u v m k D H : ℕ}
variable {F G J : ℤ[X]} {P Q : ℚ[X]}
variable {S T U V : Finset ℕ} {x y a b z c : ℤ}

def Band (P : ℚ[X]) (S : Finset ℕ) (x : ℤ) (H : ℕ) :=
  ∀ t∈S,∃ y : ℤ,P.eval (t:ℚ)=(y:ℚ) ∧ (y-x).natAbs≤ H

theorem bands (d k h : ℕ) (l : 0< d) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ P : ℚ[X],P.natDegree=d →
    ∀ x : ℤ,∀ H : ℕ,0< H → ∀ S : Finset ℕ,(∀ t∈S,t≤ N^k) → Band P S x H →
    S.card^(d*h)≤ N*H^h := by
  filter_upwards [uniform d k h l p] with N b
  intro P e x H g S a w
  apply b (P-C (x:ℚ)) (by rw [natDegree_sub_C,e]) _ g S a
  intro t j
  obtain ⟨y,i,u⟩ := w t j
  exact ⟨y-x,by rw [eval_sub,i,eval_C,Int.cast_sub],u⟩

theorem intervals (d k h : ℕ) (l : 0< d) (p : 0< h) :
    ∀ᶠ N : ℕ in atTop,∀ P : ℚ[X],P.natDegree=d →
    ∀ x H : ℕ,0< H → ∃ T : Finset ℕ,T.card^(d*h)≤ N*H^h ∧
    ∀ t y : ℕ,t≤ N^k → P.eval (t:ℚ)=(y:ℚ) → y≤ x+H → x≤ y+H → t∈T := by
  filter_upwards [bands d k h l p] with N b
  intro P z x H g
  let T : Finset ℕ := (Finset.range (N^k+1)).filter (fun t : ℕ => ∃ y : ℕ,
    P.eval (t:ℚ)=(y:ℚ) ∧ y≤ x+H ∧ x≤ y+H)
  refine ⟨T,b P z x H g T (fun _ j => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp j).1)) ?_,?_⟩
  · intro t j
    obtain ⟨y,i,u,v⟩ := (mem_filter.mp j).2
    exact ⟨y,by simpa using i,by omega⟩
  exact fun t y a i u v => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),y,i,u,v⟩

#print axioms bands
#print axioms intervals
end
end SigmaLattice
