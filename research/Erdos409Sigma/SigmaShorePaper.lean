import SigmaBuoyPaper

/-! Prime gaps and the second coefficient exclude a finite menu of affine predictions for the base alone. -/

/-! Large primes cannot cross the composite run just past a multiple of a factorial in a bounded step. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R)
open SigmaTone (ofNat seq)
variable {v : Ultrafilter ℕ} {D a b n : ℕ} {N : ℕ → ℕ}

def width (D : ℕ) := (D+2).factorial
def cell (D a : ℕ) := (a-2)/width D
def digit (D a : ℕ) : Fin (width D) :=
  ⟨(a-2)%width D,Nat.mod_lt _ (Nat.factorial_pos _)⟩

lemma split (h : a.Prime) (D : ℕ) :
    a=(digit D a).val+2+width D*cell D a := by
  have := Nat.mod_add_div (a-2) (width D)
  have := h.two_le
  change a=(a-2)%width D+2+width D*((a-2)/width D)
  omega

lemma protected_digit (h : a.Prime) (g : D+2< a) : D≤(digit D a).val := by
  by_contra! w
  have k : (digit D a).val+2 ∣ width D :=
    Nat.dvd_factorial (by omega) (by omega)
  have u : (digit D a).val+2∣a := by
    conv_rhs => rw [split h D]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_left k _)
  rcases (Nat.dvd_prime h).mp u with l|l <;> omega

lemma ordered (h : a.Prime) (k : b.Prime) (g : D+2< b)
    (l : b≤ a+D) : cell D b≤ cell D a := by
  by_contra! t
  have w := Nat.mul_le_mul_left (width D) t
  rw [Nat.mul_succ] at w
  have r := split h D
  have s := split k D
  have y := protected_digit k g
  have p := (digit D a).isLt
  omega

lemma near (h : a.Prime) (k : b.Prime) (g : D+2< a) (r : D+2< b)
    (l : |(a:ℚ)-b|≤ D) : cell D a=cell D b := by
  obtain ⟨x,y⟩ := abs_le.mp l
  have u : a≤ b+D := by exact_mod_cast (show (a:ℚ)≤ b+D by linarith)
  have w : b≤ a+D := by exact_mod_cast (show (b:ℚ)≤ a+D by linarith)
  exact (ordered k h g u).antisymm (ordered h k r w)

#print axioms split
#print axioms protected_digit
#print axioms ordered
#print axioms near
end
end SigmaShore

/-! At each standard radius a connected family of sampled primes has bounded cardinality. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R)
open SigmaTone (ofNat seq)
variable {v : Ultrafilter ℕ} {D a b n : ℕ} {N : ℕ → ℕ}

def Partitions {K : Type} [Field K] [LinearOrder K] (Q : ℕ → K) :=
  ∀ D : ℕ,∃ (f : ℕ → K) (t : ℕ → Fin (width D)),
    (∀ i j,|Q i-Q j|≤(D:K) → f i=f j) ∧ (∀ i j,f i=f j → t i=t j → Q i=Q j)

lemma numeral (v : Ultrafilter ℕ) (n : ℕ) :
    (n:R v)=((fun _ : ℕ => (n:ℚ)):R v) := by
  induction n with
  | zero => simp only [Nat.cast_zero];rfl
  | succ n ih => simp only [Nat.cast_succ,ih];rfl

lemma partitions {q : ℕ → ℕ → ℕ} (g : Tendsto N v atTop)
    (h : SigmaTone.Track v N 5 q) : Partitions (seq v q) := by
  intro D
  have w (i : ℕ) : ∀ᶠ n in v,∃ t : Fin (width D),digit D (q n i)=t :=
    .of_forall fun _ => ⟨_,rfl⟩
  choose t z using fun i => Ultrafilter.eventually_exists_iff.mp (w i)
  let f := fun i => ofNat v (fun n => cell D (q n i))
  refine ⟨f,t,?_,?_⟩
  · intro i j u
    rw [abs_le,numeral v D,SigmaTone.seq,SigmaTone.seq,ofNat,ofNat,←Germ.coe_sub,←Germ.coe_neg] at u
    apply SigmaQuay.eq_at.mpr
    filter_upwards [h i,h j,g.eventually (eventually_gt_atTop (D+2)),
      Germ.coe_le.mp u.1,Germ.coe_le.mp u.2] with n a b l r s
    exact near a.1 b.1 (l.trans a.2.1) (l.trans b.2.1) (abs_le.mpr ⟨r,s⟩)
  intro i j u l
  apply SigmaQuay.eq_at.mpr
  filter_upwards [h i,h j,SigmaQuay.eq_at.mp u,z i,z j] with n a b k e r
  change cell D (q n i)=cell D (q n j) at k
  calc
    q n i = _ := split a.1 D
    _ = q n j := by rw [k,e,l,←r];exact (split b.1 D).symm

#print axioms numeral
#print axioms partitions
end
end SigmaShore

/-! In a minimal finite alphabet supporting arbitrarily long blocks every symbol has bounded gaps within those blocks. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
variable {I : Type} {c : ℕ → I} {S : Finset I} {y : I}

def Thick (c : ℕ → I) (S : Finset I) := ∀ n : ℕ,∃ i,∀ j≤ n,c (i+j)∈S

lemma essential (h : (Set.range c).Finite) :
    ∃ S : Finset I,S.Nonempty ∧ Thick c S ∧
    ∀ y∈S,∃ d : ℕ,∀ i,(∀ j≤ d,c (i+j)∈S) → ∃ j≤ d,c (i+j)=y := by
  let Z := h.toFinset
  let U := {T : Finset I | T⊆Z ∧ Thick c T}
  have k : U.Finite := Z.powerset.finite_toSet.subset fun _ m => mem_powerset.mpr m.1
  have t : U.Nonempty := by
    refine ⟨Z,Finset.Subset.refl _,fun n => ⟨0,?_⟩⟩
    intro j _
    exact h.mem_toFinset.mpr ⟨_,rfl⟩
  obtain ⟨T,⟨z,w⟩,b⟩ := k.exists_minimal t
  obtain ⟨i,r⟩ := w 0
  refine ⟨T,⟨_,r 0 le_rfl⟩,w,?_⟩
  intro y l
  have a : ¬Thick c (T.erase y) := by
    intro e
    exact notMem_erase y T (b ⟨(erase_subset _ _).trans z,e⟩ (erase_subset _ _) l)
  unfold Thick at a
  push Not at a
  obtain ⟨d,u⟩ := a
  refine ⟨d,fun i p => ?_⟩
  obtain ⟨j,h,k⟩ := u i
  exact ⟨j,h,Classical.byContradiction fun e => k (mem_erase.mpr ⟨e,p _ h⟩)⟩

#print axioms essential
end
end SigmaShore

/-! Choose a run of equal colors with a uniform gap bound and all intermediate colors in the required alphabet. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
variable {I : Type} {c : ℕ → I} {S : Finset I} {y : I}

lemma visits {d : ℕ} (t : Thick c S) (w : ∀ i,(∀ j≤ d,c (i+j)∈S) → ∃ j≤ d,c (i+j)=y)
    (n : ℕ) : ∃ p : ℕ → ℕ,StrictMono p ∧ (∀ i≤ n,c (p i)=y) ∧
      ∀ i< n,p (i+1)≤ p i+(2*d+1) ∧ ∀ j,p i≤ j → j< p (i+1) → c j∈S := by
  obtain ⟨a,h⟩ := t (n*(d+1)+d)
  have l (i : ℕ) : ∃ k≤ d,i≤ n → c (a+i*(d+1)+k)=y := by
    by_cases r : i≤ n
    · obtain ⟨k,u,b⟩ := w (a+i*(d+1)) (fun j z => by
        rw [add_assoc]
        exact h _ (Nat.add_le_add (Nat.mul_le_mul_right _ r) z))
      exact ⟨k,u,fun _ => b⟩
    exact ⟨0,Nat.zero_le _,fun t => (r t).elim⟩
  choose k g z using l
  let p := fun i => a+i*(d+1)+k i
  have r (i) : p i< p (i+1) ∧ p (i+1)≤ p i+(2*d+1) := by
    dsimp only [p]
    rw [Nat.succ_mul]
    have := g i
    have := g (i+1)
    omega
  refine ⟨p,strictMono_nat_of_lt_succ (fun i => (r i).1),z,fun i u => ⟨(r i).2,?_⟩⟩
  intro j e b
  have y := Nat.mul_le_mul_right (d+1) (show i+1≤ n from u)
  have f := g (i+1)
  dsimp only [p] at e b
  exact (show a+(j-a)=j by omega) ▸ h (j-a) (by omega)

#print axioms visits
end
end SigmaShore

/-! At a least-weight recurrent color, bounded displacement per step contradicts the prime gaps. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
variable {I : Type} {c : ℕ → I} {S : Finset I} {y : I}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Q : ℕ → K}

theorem slow (r : Partitions Q) (g : (Set.range c).Finite)
    (w : I → K) (z : ∀ i j,c i=c j → Q i=Q j → i=j)
    (b : ∀ i j,i≤ j → c i=c j → (∀ k,i≤ k → k< j → w (c i)≤ w (c k)) →
      |Q i-Q j|≤((j-i:ℕ):K)) : False := by
  obtain ⟨S,u,t,l⟩ := essential g
  obtain ⟨y,h,m⟩ := S.exists_min_image w u
  obtain ⟨d,s⟩ := l y h
  let L := 2*d+1
  let n := width L
  obtain ⟨p,o,k,a⟩ := visits t s n
  obtain ⟨f,v,q,e⟩ := r L
  have j (i) (u : i< n) : f (p i)=f (p (i+1)) := by
    apply q
    have y := o (Nat.lt_succ_self i)
    apply (b _ _ y.le ((k i u.le).trans (k _ u).symm) (fun j z w => by
      rw [k i u.le];exact m _ ((a i u).2 j z w))).trans
    exact Nat.cast_le.mpr (Nat.sub_le_iff_le_add'.mpr (a i u).1)
  have l (i) (h : i≤ n) : f (p i)=f (p 0) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (j i h).symm.trans (ih (by omega))
  have y : Function.Injective (fun i : Fin (n+1) => v (p i.val)) := by
    intro i j x
    have u := Nat.le_of_lt_succ i.isLt
    have g := Nat.le_of_lt_succ j.isLt
    apply Fin.ext
    exact o.injective (z _ _ ((k _ u).trans (k _ g).symm) (e _ _ ((l _ u).trans (l _ g).symm) x))
  have p := Fintype.card_le_of_injective _ y
  simp only [Fintype.card_fin] at p
  exact Nat.not_succ_le_self n p

#print axioms slow
end
end SigmaShore

/-! A bounded additive drift in scaled coordinates controls every return to a minimum absolute scale. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
variable {I : Type} {c : ℕ → I} {S : Finset I} {y : I}
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Q : ℕ → K}
variable {T X M : ℕ → K} {u : K}

lemma travel (s : ∀ i,T (i+1)=M i*T i) (e : ∀ i,X (i+1)=M i*(X i+u))
    (l : |u|≤1) (i j : ℕ) (w : i≤ j) (v : ∀ k,i≤ k → k< j → |T i|≤|T k|) :
    |T i*X j-T j*X i|≤((j-i:ℕ):K)*|T j| := by
  induction j,w using Nat.le_induction with
  | base => simp
  | succ j g ih =>
    have b : |T i*u|≤|T j| := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) l).trans (v _ g (Nat.lt_succ_self _))
    have p := ih (fun k a b => v k a (by omega))
    rw [s,e,show j+1-i=j-i+1 by omega,Nat.cast_add,Nat.cast_one,
      show T i*(M j*(X j+u))-M j*T j*X i=M j*((T i*X j-T j*X i)+T i*u) by ring,
      abs_mul,abs_mul (M j)]
    calc
      _ ≤ |M j| *(((j-i:ℕ):K)*|T j|+|T j|) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add p b)) (abs_nonneg _)
      _ = _ := by ring

theorem drift (r : Partitions Q) (g : (Set.range c).Finite)
    (z : ∀ i j,c i=c j → Q i=Q j → i=j) (f : I → K)
    (s : ∀ i,T (i+1)=M i*T i) (h : ∀ i,T i≠0) (t : (Set.range T).Finite)
    (e : ∀ i,Q (i+1)+f (c (i+1))=M i*(Q i+f (c i)+u)) (l : |u|≤1) : False := by
  let p := fun i => (c i,T i)
  have w : (Set.range p).Finite :=
    (g.prod t).subset (by rintro _ ⟨i,rfl⟩;exact ⟨⟨i,rfl⟩,⟨i,rfl⟩⟩)
  apply slow r w (fun k => |k.2|) (fun i j a => z i j (congrArg Prod.fst a))
  intro i j b k a
  obtain ⟨y,x⟩ := (show c i=c j ∧ T i=T j by simpa only [p,Prod.mk.injEq] using k)
  have m := travel (X:=fun i => Q i+f (c i)) s e l i j b a
  simp only [x,y,←mul_sub,add_sub_add_right_eq_sub,abs_mul] at m
  rw [abs_sub_comm]
  exact le_of_mul_le_mul_left (m.trans_eq (mul_comm _ _)) (abs_pos.mpr (h _))

#print axioms travel
#print axioms drift
end
end SigmaShore

/-! When the denominator has degree zero the square times the numerator is transported by an exact polynomial identity. -/

namespace SigmaShore
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaDock (Stable Path transfer)
open SigmaRail (Charts line phi)
variable {F : Type} [Field F] {m b : F} {p : F[X]} {d n i : ℕ}
variable {G : ℕ → RatFunc F} {M B : ℕ → F}

lemma trivial_denom (s : Stable G M B 0) (i : ℕ) : (G i).denom=1 := by
  have h := eq_C_of_natDegree_eq_zero (s.1 i)
  have u : (G i).denom.coeff 0=1 := by
    rw [←s.1 i,coeff_natDegree,(RatFunc.monic_denom _).leadingCoeff]
  rwa [u,C_1] at h

def nextP (p : F[X]) := (p+1)*phi F-1
def state (p : F[X]) := p*X^2

lemma transform (c : Charts G M B) (s : Stable G M B 0) (i : ℕ) :
    (state (G (i+1)).num).comp (line (M i) (B i))=nextP (G i).num := by
  rw [state,mul_comp,pow_comp,X_comp,SigmaDock.update c s,pow_zero,C_1,one_mul,
    transfer,trivial_denom s]
  rfl

lemma state_len (h : p.natDegree=n) (g : 0< n) :
    (state p).natDegree=n+2 := by
  rw [state,natDegree_mul (ne_zero_of_natDegree_gt (h.symm ▸ g)) (pow_ne_zero _ X_ne_zero),
    natDegree_X_pow,h]

lemma state_top (g : 0< n) (p : F[X]) :
    (state p).coeff (n+1)=p.coeff (n-1) := by
  rw [state,show n+1=n-1+2 by omega,coeff_mul_X_pow]

lemma next_top (h : p.natDegree=n) (g : 1< n) :
    (nextP p).coeff (n+1)=p.coeff (n-1)+p.leadingCoeff := by
  have t : nextP p=p*X^2+p*X+p+(X^2+X) := by rw [nextP,phi];ring
  have y : (X^2+X:F[X]).natDegree< n+1 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [natDegree_X_pow,natDegree_X]
    omega
  rw [t,coeff_add,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt y,
    coeff_eq_zero_of_natDegree_lt (p:=p) (by omega),coeff_mul_X,add_zero,add_zero,←h,coeff_natDegree]
  rw [h,show n+1=n-1+2 by omega,coeff_mul_X_pow]

#print axioms trivial_denom
#print axioms transform
#print axioms state_len
#print axioms state_top
#print axioms next_top
end
end SigmaShore

/-! For degree at least two the translated base moves by the reciprocal of the state degree before rescaling. -/

namespace SigmaShore
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaDock (Stable Path transfer)
open SigmaRail (Charts line phi)
variable {F : Type} [Field F] {m b : F} {p : F[X]} {d n i : ℕ}
variable {G : ℕ → RatFunc F} {M B : ℕ → F}

lemma motion {t r u v z : F} (a : m≠0) (k : v≠0) (y : z≠0)
    (g : v*m^(n+2)=u) (h : m^(n+1)*(r+z*b*v)=t+u) :
    b+r/(z*v)=m*(t/(z*u)+1/z) := by
  have d : t=m^(n+1)*(r+z*b*v)-u := by rw [h,add_sub_cancel_right]
  rw [d,←g,pow_succ m (n+1)]
  field_simp
  ring

def adjust (n : ℕ) (p : F[X]) := p.coeff (n-1)/(((n+2:ℕ):F)*p.leadingCoeff)

lemma two (c : Charts G M B) (s : Stable G M B 0) (h : (G i).num.natDegree=n) (g : 1< n) :
    M i^(n+1)*((G (i+1)).num.coeff (n-1)+
      ((n+2:ℕ):F)*B i*(G (i+1)).num.leadingCoeff)=
      (G i).num.coeff (n-1)+(G i).num.leadingCoeff := by
  have y := (SigmaDock.preserve c s (i:=i) (by omega)).1.trans h
  have w := SigmaRail.second (c.nz i) (B i) (n:=n+1) (state_len y (by omega))
  rw [transform c s,next_top h g,state_top (by omega),state,show n+1+1=n+2 from rfl,
    coeff_mul_X_pow,show (G (i+1)).num.coeff n=(G (i+1)).num.leadingCoeff by
      rw [←y,coeff_natDegree],←Nat.cast_succ] at w
  exact w.symm

lemma adjusted [CharZero F] (c : Charts G M B) (s : Stable G M B 0)
    (h : (G i).num.natDegree=n) (g : 1< n) :
    B i+adjust n (G (i+1)).num=M i*(adjust n (G i).num+1/((n+2:ℕ):F)) := by
  obtain ⟨k,r⟩ := SigmaDock.preserve c s (i:=i) (by omega)
  rw [h,pow_zero,one_mul] at r
  have a := leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (by omega : 0<(G (i+1)).num.natDegree))
  exact motion (c.nz i) a (Nat.cast_ne_zero.mpr (by omega : n+2≠0)) r (two c s h g)

#print axioms motion
#print axioms two
#print axioms adjusted
end
end SigmaShore

/-! Products of slopes lie in a finite set because the state degree is fixed and leading coefficients range over a finite set. -/

namespace SigmaShore
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaDock (Stable Path transfer)
open SigmaRail (Charts line phi)
variable {F : Type} [Field F] {m b : F} {p : F[X]} {d n i : ℕ}
variable {G : ℕ → RatFunc F} {M B : ℕ → F}

theorem scales (c : Charts G M B) (s : Stable G M B 0) (g : 0<(G 0).num.natDegree) :
    ∃ T : ℕ → F,(∀ i,T (i+1)=M i*T i) ∧ (∀ i,T i≠0) ∧ (Set.range T).Finite := by
  let T := fun i => ∏ j∈range i,M j
  have r (i) : T (i+1)=M i*T i := by simp only [T,prod_range_succ];exact mul_comm _ _
  have t (i) : T i≠0 := prod_ne_zero_iff.mpr fun j _ => c.nz j
  refine ⟨T,r,t,?_⟩
  let n := (G 0).num.natDegree
  have z := SigmaDock.advance c s g
  have w (i) : (G i).num.leadingCoeff*T i^(n+2)=(G 0).num.leadingCoeff := by
    induction i with
    | zero => simp [T]
    | succ i ih =>
      have b := (SigmaDock.preserve c s (i:=i) (by have := z i;omega)).2
      rw [z i,pow_zero,one_mul] at b
      rw [r,mul_pow,←mul_assoc,b,ih]
  have h : ∀ f∈Set.range G,{x : F | f.num.leadingCoeff*x^(n+2)=(G 0).num.leadingCoeff}.Finite := by
    rintro _ ⟨i,rfl⟩
    apply SigmaDock.finite_power _ (by omega)
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by rwa [z i]))
  apply (c.finite.biUnion h).subset
  rintro _ ⟨i,rfl⟩
  exact Set.mem_biUnion (Set.mem_range_self i) (w i)

#print axioms scales
end
end SigmaShore

/-! No state with a nonlinear polynomial cofactor can occur in the stable polynomial part of a sampled path. -/

namespace SigmaShore
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaDock (Stable Path transfer)
open SigmaRail (Charts line phi)
variable {F : Type} [Field F] {m b : F} {p : F[X]} {d n i : ℕ}
variable {G : ℕ → RatFunc F} {M B : ℕ → F}
variable {K : Type} [Field K] [Algebra F K] {Q A : ℕ → K}
local notation "ι" => algebraMap F K

lemma read (c : Path G M B Q A) (s : Stable G M B 0) (i : ℕ) :
    aeval (Q i) (G i).num=A i := by
  rw [c.evaluate,trivial_denom s,map_one,mul_one]

variable [CharZero F] [LinearOrder K] [IsStrictOrderedRing K]

lemma low (c : Path G M B Q A) (s : Stable G M B 0)
    (r : Partitions Q) (z : Function.Injective fun i => A i*Q i^2) :
    (G 0).num.natDegree≤1 := by
  by_contra! h
  let n := (G 0).num.natDegree
  have g : 0< n := by unfold n;omega
  obtain ⟨T,t,u,y⟩ := scales c.toCharts s g
  have m : (Set.range (fun i => ι (T i))).Finite :=
    (y.image (ι)).subset (by rintro _ ⟨i,rfl⟩;exact ⟨_,⟨i,rfl⟩,rfl⟩)
  refine drift (u:=1/((n+2:ℕ):K)) (M:=fun i => ι (M i)) r c.finite ?_
    (fun p => ι (adjust n p.num)) (fun i => by rw [t,map_mul])
    (fun i => (map_ne_zero (ι)).mpr (u i)) m ?_ ?_
  · intro i j b e
    apply z
    change A i*Q i^2=A j*Q j^2
    rw [←read c s i,←read c s j,b,e]
  · intro i
    have b := congrArg (ι) (adjusted c.toCharts s (SigmaDock.advance c.toCharts s g i) h)
    rw [map_add,map_mul,map_add,map_div₀,map_one,map_natCast] at b
    rw [c.step,add_assoc,b]
    ring
  rw [abs_of_pos (by positivity)]
  exact div_le_self (by norm_num) (by exact_mod_cast (by omega : 1≤ n+2))

theorem linear (c : Path G M B Q A) (s : Stable G M B 0)
    (r : Partitions Q) (z : Function.Injective fun i => A i*Q i^2) (i : ℕ) :
    (G i).num.natDegree≤1 := by
  have l : Partitions (fun n => Q (i+n)) := by
    intro d
    obtain ⟨f,t,k,g⟩ := r d
    exact ⟨fun n => f (i+n),fun n => t (i+n),fun _ _ => k _ _,fun _ _ => g _ _⟩
  have h := low (c.later i) (s.later i) l (fun _ _ e => Nat.add_left_cancel (z e))
  simpa only [add_zero] using h

#print axioms read
#print axioms low
#print axioms linear
end
end SigmaShore

/-! Transfer any finite list of affine pairs back to a sufficiently long ordinary segment. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R point point_mk)
open SigmaTone (Track Pair seq ofNat through)
variable {v : Ultrafilter ℕ} {N : ℕ → ℕ} {a q : ℕ → ℕ → ℕ} {j : ℕ}
local notation "A" => seq v a
local notation "Q" => seq v q

structure Series (v : Ultrafilter ℕ) (N : ℕ → ℕ) (a q : ℕ → ℕ → ℕ) : Prop where
  tend : Tendsto N v atTop
  left : Track v N 5 a
  right : Track v N 5 q
  step : ∀ i,∀ᶠ n in v,Pair (a n) (q n) i
  rem : ∀ i,∀ᶠ n in v,q n i%3=2

lemma specialize {x y : ℕ → ℕ} {m b : R v} (w : ofNat v y=m*ofNat v x+b) :
    ∀ᶠ n in v,(y n:ℚ)=point m n*x n+point b n := by
  rw [←point_mk m,←point_mk b,ofNat,ofNat,←Germ.coe_mul,←Germ.coe_add,Germ.coe_eq] at w
  exact w

lemma no_pair (c : Series v N a q) (u w m b : Fin j → R v)
    (z : ∀ i,∃ t,A (i+1)=u t*Q i+w t ∧ Q (i+1)=m t*Q i+b t) : False := by
  obtain ⟨B,y⟩ := SigmaHelm.affine 5 j
  let L := B+1
  have g (i : ℕ) : ∀ᶠ n in v,∃ t,
      (a n (i+1):ℚ)=point (u t) n*q n i+point (w t) n ∧
      (q n (i+1):ℚ)=point (m t) n*q n i+point (b t) n := by
    obtain ⟨t,h,r⟩ := z i
    exact ((specialize h).and (specialize r)).mono fun _ k => ⟨t,k⟩
  obtain ⟨n,s,t,l,r,e⟩ := ((through L (fun i _ => c.left i)).and
    ((through L (fun i _ => c.right i)).and ((through L (fun i _ => c.step i)).and
    ((through L (fun i _ => c.rem i)).and (through L (fun i _ => g i)))))).exists
  apply Nat.not_succ_le_self B
  apply y (N n) L (a n) (q n) s t (fun i k => l i k.le) r ℚ 0
    (fun i => point (u i) n) (fun i => point (w i) n) 0
    (fun i => point (m i) n) (fun i => point (b i) n)
  intro i h
  simpa only [Pi.zero_apply,zero_mul,zero_add] using e i h.le

#print axioms specialize
#print axioms no_pair
end
end SigmaShore

/-! The remaining degree-one or constant cofactors would put both outputs on finitely many affine rules. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R point point_mk)
open SigmaTone (Track Pair seq ofNat through)
variable {v : Ultrafilter ℕ} {N : ℕ → ℕ} {a q : ℕ → ℕ → ℕ} {j : ℕ}
local notation "A" => seq v a
local notation "Q" => seq v q
open Polynomial
open SigmaQuay (fieldOf)
open SigmaDock (Path Stable)
variable {τ : ℕ → ℕ} {G : ℕ → RatFunc (fieldOf v τ)} {M B : ℕ → fieldOf v τ}
local notation "D" => fieldOf v τ
local notation "ι" => algebraMap D (R v)

lemma small {p : D[X]} (l : p.natDegree≤1) (x : R v) :
    aeval x p=ι (p.coeff 1)*x+ι (p.coeff 0) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree<2)]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one,map_add,
    aeval_C,map_mul,aeval_X,add_comm]

theorem exclude (k : Series v N a q) (c : Path G M B Q A) (s : Stable G M B 0)
    (z : Function.Injective fun i => A i*Q i^2) : False := by
  have t := linear c s (partitions k.tend k.right) z
  let S := Set.range G ×ˢ Set.range M ×ˢ Set.range B
  let : Fintype S := (c.finite.prod (c.slopes.prod c.shifts)).fintype
  let f := (Fintype.equivFin S).symm
  let u := fun i => (f i).val.1.num
  let m := fun i => (f i).val.2.1
  let b := fun i => (f i).val.2.2
  apply no_pair k (fun i => ι ((u i).coeff 1*m i))
    (fun i => ι ((u i).coeff 1*b i+(u i).coeff 0)) (fun i => ι (m i)) (fun i => ι (b i))
  intro i
  let j : S := ⟨(G (i+1),M i,B i),⟨i+1,rfl⟩,⟨i,rfl⟩,⟨i,rfl⟩⟩
  obtain ⟨n,h⟩ := f.surjective j
  refine ⟨n,?_,?_⟩
  · simp only [u,b,m,h,j]
    rw [←read c s,small (t _),c.step,map_mul,map_add,map_mul]
    ring
  simp only [m,b,h,j]
  exact c.step _

#print axioms small
#print axioms exclude
end
end SigmaShore

/-! Every case on the stabilized denominator tail has now been excluded. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
open SigmaReed (R point point_mk)
open SigmaTone (Track Pair seq ofNat through)
variable {v : Ultrafilter ℕ} {N : ℕ → ℕ} {a q : ℕ → ℕ → ℕ} {j : ℕ}
local notation "A" => seq v a
local notation "Q" => seq v q
open Polynomial
open SigmaQuay (fieldOf)
open SigmaDock (Path Stable)
variable {τ : ℕ → ℕ} {G : ℕ → RatFunc (fieldOf v τ)} {M B : ℕ → fieldOf v τ}
local notation "D" => fieldOf v τ
local notation "ι" => algebraMap D (R v)

def later (a : ℕ → ℕ → ℕ) (n : ℕ) (i j : ℕ) := a i (n+j)

lemma Series.later_at (k : Series v N a q) (n : ℕ) :
    Series v N (later a n) (later q n) := by
  refine ⟨k.tend,fun _ => k.left _,fun _ => k.right _,?_,fun _ => k.rem _⟩
  intro i
  simp only [Pair,later,←add_assoc]
  exact k.step _

lemma Series.stable (k : Series v N a q) (c : Path G M B Q A)
    (z : Function.Injective fun i => A i*Q i^2) {d : ℕ} (s : Stable G M B d) : False := by
  have u (i : ℕ) : SigmaBuoy.Prime (A i) :=
    ⟨_,(k.left i).mono fun _ h => h.1,rfl⟩
  have y (i : ℕ) : SigmaBuoy.Prime (Q i) :=
    ⟨_,(k.right i).mono fun _ h => h.1,rfl⟩
  have t := SigmaBuoy.polynomial c s u y
  subst d
  exact exclude k c s z

lemma Series.impossible (k : Series v N a q) (c : Path G M B Q A)
    (z : Function.Injective fun i => A i*Q i^2) : False := by
  obtain ⟨n,d,g⟩ := SigmaDock.stabilize c.toCharts
  exact (k.later_at n).stable (c.later n) (fun _ _ e => Nat.add_left_cancel (z e)) g

#print axioms Series.later_at
#print axioms Series.stable
#print axioms Series.impossible
end
end SigmaShore

/-! For a fixed number of affine predictions of just the next square base, chain length is uniformly bounded. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
open SigmaTone (seq)
open SigmaChord (view)
open SigmaQuay (Data Follows)
open SigmaSieve (Chain)
variable {v : Ultrafilter ℕ} {N τ a q : ℕ → ℕ}

theorem impossible (c : Data v N τ a q) : False := by
  obtain ⟨G,M,B,h,w,u⟩ := SigmaRail.charts c
  obtain ⟨_,_,_,y⟩ := c.lines
  have k : Series v N (view τ a) (view τ q) := ⟨c.tend,c.left,c.right,c.step,c.rem⟩
  apply k.impossible (G:=G) (M:=M) (B:=B) _ (SigmaHelm.rises c.toChain).injective
  exact ⟨h,c.trans,fun _ z => SigmaQuay.finite_hits y (SigmaQuay.triple c.toSample) z,w,u⟩

theorem bounded (j : ℕ) : ∃ B : ℕ,∀ N L a q,Chain N L a q →
    ∀ m b : Fin j → ℚ,(∀ i< L,∃ t,(q (i+1):ℚ)=m t*q i+b t) → L≤ B :=
  SigmaQuay.reduce (fun _ _ _ _ _ => impossible) j

#print axioms impossible
#print axioms bounded
end
end SigmaShore

/-! The same length bound applies to coefficients in any field of characteristic zero. -/

namespace SigmaShore
noncomputable section
open Filter Finset
open scoped Classical
open SigmaTone (seq)
open SigmaChord (view)
open SigmaQuay (Data Follows)
open SigmaSieve (Chain)
variable {v : Ultrafilter ℕ} {N τ a q : ℕ → ℕ}

theorem affine (j : ℕ) : ∃ B : ℕ,∀ N L a q,Chain N L a q →
    ∀ (K : Type) [Field K] [CharZero K] (m b : Fin j → K),
    (∀ i< L,∃ t,(q (i+1):K)=m t*q i+b t) → L≤ B := by
  obtain ⟨B,h⟩ := bounded j
  refine ⟨B,?_⟩
  intro N L a q c K _ _ m b w
  obtain ⟨p,k⟩ := SigmaHelm.descend K
  apply h _ _ _ _ c (fun t => p (m t)) (fun t => p (b t))
  intro i g
  obtain ⟨t,y⟩ := w _ g
  have z := congrArg p y
  rw [k,map_add,mul_comm (m t),←nsmul_eq_mul,map_nsmul,nsmul_eq_mul,mul_comm] at z
  exact ⟨t,z⟩

theorem offsets (j : ℕ) : ∃ B : ℕ,∀ N L a q,Chain N L a q →
    ∀ H : Fin j → ℤ,(∀ i< L,∃ t,(q (i+1):ℤ)-q i=H t) → L≤ B := by
  obtain ⟨B,h⟩ := bounded j
  refine ⟨B,?_⟩
  intro N L a q c H w
  apply h _ _ _ _ c (fun _ => 1) (fun t => (H t:ℚ))
  intro i g
  obtain ⟨t,y⟩ := w _ g
  refine ⟨t,?_⟩
  rw [one_mul]
  exact_mod_cast (sub_eq_iff_eq_add'.mp y)

#print axioms affine
#print axioms offsets
end
end SigmaShore
