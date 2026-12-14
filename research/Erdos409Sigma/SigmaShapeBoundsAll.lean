import SigmaRigidPathsAll
import SigmaLatticeAll
import SigmaDyadicAll

/-! Inputs giving unusually small values of any one of the two prime coordinates can be put on a short exceptional list. The heights of the coefficients do not enter the estimate. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}

def Big (N h d x : ℕ) := N^(d*h-4)< x^h

def Short (N h : ℕ) :=
  ∀ P : ℚ[X],1≤ P.natDegree → P.natDegree≤3 →
    ∃ S : Finset ℕ,S.card^h≤ N^(h-1) ∧
    ∀ t x : ℕ,t≤ N^2 → P.eval (t:ℚ)=(x:ℚ) → t∉S → Big N h P.natDegree x

lemma individual (d h : ℕ) (l : 1≤ d) (b : d≤3) (u : 5≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ P : ℚ[X],P.natDegree=d →
      ∃ S : Finset ℕ,S.card^h≤ N^(h-1) ∧
      ∀ t x : ℕ,t≤ N^2 → P.eval (t:ℚ)=(x:ℚ) → t∉S → Big N h P.natDegree x := by
  have g : h≠0 := by omega
  filter_upwards [SigmaLattice.intervals d 2 h l (by omega),
    eventually_ge_atTop 1] with N v n
  intro P e
  let H := Nat.nthRoot h (N^(d*h-4))
  have t : 1≤ H := (Nat.le_nthRoot_iff g).mpr (by rw [one_pow];exact Nat.one_le_pow _ _ n)
  have y : H^h≤ N^(d*h-4) := (Nat.le_nthRoot_iff g).mp le_rfl
  obtain ⟨S,j,k⟩ := v _ e 0 H t
  refine ⟨S,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (show d≠0 by omega)).mp
    rw [←pow_mul,mul_comm h,←pow_mul]
    apply (j.trans (Nat.mul_le_mul_left N y)).trans
    rw [←pow_succ']
    apply Nat.pow_le_pow_right n
    interval_cases d <;> omega
  intro t x a i z
  by_contra! o
  have m : x≤ H := (Nat.le_nthRoot_iff g).mpr (by rw [←e];exact le_of_not_gt o)
  exact z (k t x a i (by omega) (by omega))

theorem short (h : ℕ) (u : 5≤ h) : ∀ᶠ N : ℕ in atTop,Short N h := by
  filter_upwards [individual 1 h (by decide) (by decide) u,
    individual 2 h (by decide) (by decide) u,individual 3 h (by decide) (by decide) u]
    with N x y z
  intro P p j
  have d : P.natDegree=1 ∨ P.natDegree=2 ∨ P.natDegree=3 := by omega
  rcases d with d|d|d
  · exact x _ d
  · exact y _ d
  exact z _ d

#print axioms individual
#print axioms short
end
end SigmaShapeBounds

/-! For a fixed polynomial path a single list of parameters handles all rows simultaneously. A coordinate of degree two or three must be large even if it occurs at just one row. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}

def Sizes (N K h : ℕ) (Z : ℕ → Frame) (Q₀ A₀ : ℕ → ℕ) :=
  ∀ i≤ K,Big N h (Z i).1.natDegree (Q₀ i) ∧ Big N h (Z i).2.natDegree (A₀ i)

lemma path (v : Short N h) (p : 5≤ h) (Z : ℕ → Frame) (K : ℕ) :
    ∃ S : Finset ℕ,S.card≤(2*(K+1))*Nat.nthRoot h (N^(h-1)) ∧
      ∀ Q₀ A₀,Matches N K Z Q₀ A₀ → min (Q₀ 0) (A₀ 0)∉S → Sizes N K h Z Q₀ A₀ := by
  by_cases z : Rigid K Z
  swap
  · exact ⟨∅,Nat.zero_le _,fun _ _ g => (z g.2.1).elim⟩
  have m : ∀ i∈range (K+1),1≤(Z i).1.natDegree ∧ (Z i).1.natDegree≤3 ∧
      1≤(Z i).2.natDegree ∧ (Z i).2.natDegree≤3 := by
    intro i j
    have y := z.nonlinear i (Nat.le_of_lt_succ (mem_range.mp j))
    unfold Nonlinear at y
    omega
  choose! F a w using fun i j => v (Z i).1 (m i j).1 (m i j).2.1
  choose! G b r using fun i j => v (Z i).2 (m i j).2.2.1 (m i j).2.2.2
  refine ⟨(range (K+1)).biUnion F ∪ (range (K+1)).biUnion G,?_,?_⟩
  · rw [two_mul,add_mul]
    conv_rhs => rw [←card_range (K+1)]
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (card_biUnion_le_card_mul _ _ _
      (fun i j => (Nat.le_nthRoot_iff (by omega : h≠0)).mpr (a i j)))
      (card_biUnion_le_card_mul _ _ _
        (fun i j => (Nat.le_nthRoot_iff (by omega : h≠0)).mpr (b i j)))
  intro Q A l d i j
  have k : i∈range (K+1) := mem_range.mpr (Nat.lt_succ_of_le j)
  have s := SigmaContinuation.min_upper (l.1.run.row 0 (Nat.zero_le _))
  have e := l.1.fits i j
  exact ⟨w i k _ _ s e.1 (fun t => d (mem_union_left _ (mem_biUnion.mpr ⟨i,k,t⟩))),
    r i k _ _ s e.2 (fun t => d (mem_union_right _ (mem_biUnion.mpr ⟨i,k,t⟩)))⟩

#print axioms path
end
end SigmaShapeBounds

/-! The exceptional sets are lists of input pairs, obtained from parameters via the initial frame. The cardinality estimate pays once for all paths, even when their parameters overlap. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}

def Full (N K h : ℕ) (L : Finset (ℕ → Frame)) (Q₀ A₀ : ℕ → ℕ) :=
  ∃ Z∈L,Matches N K Z Q₀ A₀ ∧ Sizes N K h Z Q₀ A₀

lemma multiple (e : Short N h) (p : 5≤ h) (K : ℕ) (L : Finset (ℕ → Frame)) :
    ∃ J : Finset (ℕ × ℕ),
      J.card≤ L.card*(2*(K+1)*Nat.nthRoot h (N^(h-1))) ∧
      ∀ Q₀ A₀,Seen N K L Q₀ A₀ → (Q₀ 0,A₀ 0)∉J → Full N K h L Q₀ A₀ := by
  choose S j k using fun Z => path e p Z K
  let F := fun Z : ℕ → Frame => (S Z).image (SigmaTurning.pick (Z 0))
  refine ⟨L.biUnion F,card_biUnion_le_card_mul _ _ _ (fun i _ => card_image_le.trans (j i)),?_⟩
  rintro Q A ⟨Z,m,t⟩ v
  refine ⟨Z,m,t,k Z _ _ t ?_⟩
  exact fun i => v (mem_biUnion.mpr ⟨Z,m,mem_image.mpr
    ⟨_,i,(t.1.fits 0 (Nat.zero_le _)).pick_eq⟩⟩)

lemma count (n : 0< N) (u : 32≤ h)
    (g : (2*(K+1))^(3*h)≤ N) (a : L.card^(3*h)≤ N)
    (v : J.card≤ L.card*(2*(K+1)*Nat.nthRoot h (N^(h-1)))) :
    J.card^(3*h)≤ N^(3*h-1) := by
  have j : (Nat.nthRoot h (N^(h-1)))^h≤ N^(h-1) :=
    (Nat.le_nthRoot_iff (show h≠0 by omega)).mp le_rfl
  apply (Nat.pow_le_pow_left v (3*h)).trans
  rw [mul_pow,mul_pow]
  apply (Nat.mul_le_mul a (Nat.mul_le_mul g (le_refl _))).trans
  rw [mul_comm 3 h,pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left j 3))).trans
  rw [←pow_mul,←pow_succ',←pow_succ']
  exact Nat.pow_le_pow_right n (by omega)

#print axioms multiple
#print axioms count
end
end SigmaShapeBounds

/-! Combine the new lists with the earlier exact exceptions. The resulting bound holds simultaneously for every realization, with one list per family of equations. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}

open SigmaAtlas (Bidegree Residues)
open SigmaRigidPaths (OnAny)

lemma scale_up (p : 0< N) (w : 0< d) (j : d≤ k) (e : q^d≤ N^(d-1)) :
    q^k≤ N^(k-1) := by
  apply (Nat.pow_le_pow_iff_left (show d≠0 by omega)).mp
  rw [←pow_mul,mul_comm k,pow_mul]
  apply (Nat.pow_le_pow_left e k).trans
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right p (by
    rw [Nat.sub_mul,Nat.sub_mul,mul_comm d k];omega)

lemma combine {I : Finset (ℕ × ℕ)} (v : 32≤ h) (n : 2^(6*h)≤ N)
    (a : I.card^48≤ N^47) (b : J.card^(3*h)≤ N^(3*h-1)) :
    (I∪J).card^(6*h)≤ N^(6*h-1) := by
  have u : 0< N := lt_of_lt_of_le (by positivity) n
  have p : I.card^(3*h)≤ N^(3*h-1) :=
    scale_up (d:=48) u (by decide) (by omega) a
  have w : (max I.card J.card)^(3*h)≤ N^(3*h-1) := by
    rcases le_total I.card J.card with j|j
    · rwa [max_eq_right j]
    rwa [max_eq_left j]
  have x : (I∪J).card≤2*max I.card J.card := (card_union_le _ _).trans (by omega)
  apply (Nat.pow_le_pow_left x (6*h)).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul n (le_refl _)).trans
  rw [show 6*h=3*h*2 by omega,pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 2)).trans
  rw [←pow_mul,←pow_succ']
  exact Nat.pow_le_pow_right u (by omega)

def Starts (N K h : ℕ) (D : Finset (Polynomial (ℤ[X]))) (J : Finset (ℕ × ℕ))
    (L : Finset (ℕ → Frame)) :=
  ∀ Q₀ A₀,Run N (K+2) Q₀ A₀ → Residues Q₀ → (∀ i≤2,OnAny D (Q₀ i) (A₀ i)) →
    ∃ i≤2,(Q₀ i,A₀ i)∈J ∨ Full N K h L (fun j => Q₀ (i+j)) (fun j => A₀ (i+j))

theorem list (K h n : ℕ) (z : 3≤ K) (u : 32≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),
      D.card^(12*h)≤ N → (∀ Y∈D,Bidegree n Y) →
      ∃ J : Finset (ℕ × ℕ),∃ L : Finset (ℕ → Frame),
        J.card^(6*h)≤ N^(6*h-1) ∧ L.card^(3*h)≤ N ∧ Starts N K h D J L := by
  filter_upwards [SigmaRigidPaths.family K h n z (by omega),short h (by omega),
    eventually_ge_atTop (2^(6*h)),eventually_ge_atTop ((2*(K+1))^(3*h))]
    with N w g i l
  intro D b y
  obtain ⟨_,I,L,_,p,a,_,r⟩ := w D b y
  obtain ⟨J,t,e⟩ := multiple g (by omega) K L
  have o := count (lt_of_lt_of_le (by positivity) i) u l a t
  refine ⟨I∪J,L,combine u i p o,a,?_⟩
  intro Q A f h m
  obtain ⟨j,k,d⟩ := r Q A f h m
  refine ⟨j,k,?_⟩
  rcases d with d|d
  · exact .inl (mem_union_left _ d)
  by_cases s : (Q j,A j)∈J
  · exact .inl (mem_union_right _ s)
  exact .inr (e _ _ d (by simpa using s))

#print axioms scale_up
#print axioms combine
#print axioms list
end
end SigmaShapeBounds

/-! Translate the degree alternatives into size and congruence restrictions on the actual primes. There is a large cofactor at every row, or a very large cofactor in each adjacent pair. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}

def Four (N K h : ℕ) (Q₀ A₀ : ℕ → ℕ) :=
  (∀ i≤ K,Big N h 2 (A₀ i)) ∧
    ∀ i j,0< i → i≤ j → j+1< K → Q₀ i%4=Q₀ j%4

def Five (N K h : ℕ) (Q₀ A₀ : ℕ → ℕ) :=
  (∀ i≤ K,Big N h 3 (A₀ i) ∨ Big N h 2 (Q₀ i)) ∧
    ∀ i< K,Big N h 3 (A₀ i) ∨ Big N h 3 (A₀ (i+1))

lemma four (w : Matches N K Z Q₀ A₀) (r : Sizes N K h Z Q₀ A₀)
    (e : total (Z 0)=4) (n : 2≤ N) (a : ∀ i< K,A₀ i%4=1) :
    Four N K h Q₀ A₀ := by
  have m := w.2.1.nonlinear
  have d : total (charts Z 0)=4 := (m 0 (Nat.zero_le _)).chart_degree.trans e
  have y (i) (j : i≤ K) : Record (charts Z i) (points Z Q₀ A₀ i) (Q₀ i) (A₀ i) :=
    (m i j).record (w.1.fits i j)
  refine ⟨?_,fun _ _ u l t => SigmaDyadic.prime_constant n w.2.2 d w.1.run y a u l t⟩
  intro i j
  have t := (w.1.degrees i j).trans e
  have x := m i j
  unfold Nonlinear at x
  unfold total at t
  have p : (Z i).2.natDegree=2 := by omega
  rw [←p]
  exact (r _ j).2

lemma large_cubic (w : Matches N K Z Q₀ A₀) (r : Sizes N K h Z Q₀ A₀) (j : i≤ K)
    (m : SigmaTurning.Cubic (charts Z i)) : Big N h 3 (A₀ i) := by
  have p := m.2
  have e := (w.2.1.nonlinear i j).axis_degree
  simp only [charts,SigmaRigidPaths.chart,natDegree_comp,(SigmaRigidPaths.inverse e).2.2,
    mul_one] at p
  rw [←p]
  exact (r i j).2

lemma profile (w : Full N K h L Q₀ A₀) (n : 2≤ N) (a : ∀ i< K,A₀ i%4=1) :
    Four N K h Q₀ A₀ ∨ Five N K h Q₀ A₀ := by
  obtain ⟨Z,_,v,r⟩ := w
  rcases v.2.1.types with ⟨e,_⟩|⟨e,m⟩
  · exact .inl (four v r e n a)
  right
  constructor
  · intro i j
    have k := (v.1.degrees i j).trans e
    have t := v.2.1.nonlinear i j
    unfold Nonlinear at t
    unfold total at k
    have b : (Z i).2.natDegree=3 ∨ (Z i).1.natDegree=2 := by omega
    rcases b with b|b
    · rw [←b];exact .inl (r i j).2
    rw [←b];exact .inr (r i j).1
  intro i j
  exact (m i j).imp (large_cubic v r j.le) (large_cubic v r j)

#print axioms four
#print axioms large_cubic
#print axioms profile
end
end SigmaShapeBounds

/-! A quadratic cofactor forces a state near at least fourth-power size. A cubic cofactor or quadratic base forces a state near fifth-power size. The cutoffs approach their respective exponents as h increases. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}

def High (N h d x : ℕ) := N^(d*h-8)< x^h

lemma large_a (n : 2≤ N) (e : 32≤ h) (s : Row N q a) (l : 2≤ d) (w : Big N h d a) :
    High N h (d+2) (a*q^2) := by
  have b : 0< N := by omega
  have v : 8≤ d*h := by have := Nat.mul_le_mul_right h l;omega
  have j : N^((d+2)*h-8)≤ N^(d*h-4)*N^(2*h) := by
    rw [←pow_add,add_mul]
    exact Nat.pow_le_pow_right b (by omega)
  unfold High
  rw [mul_pow,←pow_mul]
  exact j.trans_lt (Nat.mul_lt_mul_of_lt_of_le w (Nat.pow_le_pow_left s.lowQ.le _)
    (pow_pos s.primeQ.pos _))

lemma large_q (n : 2≤ N) (e : 32≤ h) (s : Row N q a) (w : Big N h 2 q) :
    High N h 5 (a*q^2) := by
  have b : 0< N := by omega
  have j : N^(5*h-8)=N^h*(N^(2*h-4))^2 := by rw [←pow_mul,←pow_add];congr 1;omega
  unfold High
  rw [j,mul_pow,←pow_mul q,show q^(2*h)=(q^h)^2 by rw [←pow_mul,mul_comm 2 h]]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s.lowA.le h))
  exact Nat.mul_lt_mul_of_pos_left
    ((Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mpr w) (pow_pos s.primeA.pos _)

lemma slow_pair (e : 32≤ h) (s : Row N q a) (w : Big N h 3 a) :
    q^h< N^(h+2) := by
  have j := Nat.pow_le_pow_left s.size h
  rw [mul_pow,←pow_mul,mul_comm 2 h,pow_mul,←pow_mul N] at j
  by_contra! l
  have u : N^(3*h-4)*(N^(h+2))^2=N^(5*h) := by rw [←pow_mul,←pow_add];congr 1;omega
  have k := Nat.mul_lt_mul_of_lt_of_le w (Nat.pow_le_pow_left l 2)
    (pow_pos (pow_pos s.primeQ.pos _) _)
  exact (not_lt.mpr j) (u ▸ k)

#print axioms large_a
#print axioms large_q
#print axioms slow_pair
end
end SigmaShapeBounds

/-! All three possible starting indices cover the same inner segment. The alternatives there involve only the actual primes and the scale. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}

variable {m : ℕ}

def Quartic (N m h : ℕ) (Q₀ A₀ : ℕ → ℕ) :=
  ∀ i≤ m,Big N h 2 (A₀ i) ∧ High N h 4 (A₀ i*(Q₀ i)^2) ∧ Q₀ i%4=Q₀ 0%4

def Quintic (N m h : ℕ) (Q₀ A₀ : ℕ → ℕ) :=
  (∀ i≤ m,High N h 5 (A₀ i*(Q₀ i)^2) ∧
    (Big N h 3 (A₀ i) ∨ Big N h 2 (Q₀ i))) ∧
    ∀ i< m, (Big N h 3 (A₀ i) ∧ Q₀ i^h< N^(h+2)) ∨
      (Big N h 3 (A₀ (i+1)) ∧ Q₀ (i+1)^h< N^(h+2))

def Obstruction (N m h : ℕ) (Q₀ A₀ : ℕ → ℕ) :=
  Quartic N m h Q₀ A₀ ∨ Quintic N m h Q₀ A₀

theorem middle (n : 2≤ N) (e : 32≤ h) (u : i≤2)
    (w : Run N (m+7) Q₀ A₀) (z : ∀ j< m+7,A₀ j%4=1)
    (c : Full N (m+5) h L (fun t => Q₀ (i+t)) (fun t => A₀ (i+t))) :
    Obstruction N m h (fun t => Q₀ (3+t)) (fun t => A₀ (3+t)) := by
  have d (t) : i+(3-i+t)=3+t := by omega
  rcases profile c n (fun j y => z (i+j) (by omega)) with a|a
  · left
    intro j p
    have r := a.1 (3-i+j) (by omega)
    have g := a.2 (3-i+0) (3-i+j) (by omega) (by omega) (by omega)
    simp only [d] at r g
    exact ⟨r,large_a n e (w.row _ (by omega)) le_rfl r,g.symm⟩
  right
  constructor
  · intro j p
    have r := a.1 (3-i+j) (by omega)
    simp only [d] at r
    refine ⟨?_,r⟩
    exact r.elim (large_a n e (w.row _ (by omega)) (by decide : 2≤3))
      (large_q n e (w.row _ (by omega)))
  intro j p
  have r := a.2 (3-i+j) (by omega)
  simp only [d,show i+(3-i+j+1)=3+(j+1) by omega] at r
  exact r.imp (fun v => ⟨v,slow_pair e (w.row _ (by omega)) v⟩)
    (fun v => ⟨v,slow_pair e (w.row _ (by omega)) v⟩)

#print axioms middle
end
end SigmaShapeBounds

/-! Turn the exceptional pairs into a common list of signed differences for all segments at once. The hypotheses on the intermediate rows are independent of the chosen equations. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}
variable {m : ℕ} {E' : Finset (ℤ × ℤ)}
open SigmaAtlas (Bidegree Residues)
open SigmaRigidPaths (OnAny)

def Marked (D : Finset (Polynomial (ℤ[X]))) (Q₀ A₀ : ℕ → ℕ) (j : ℕ) :=
  ∀ i≤2,OnAny D (Q₀ (j+i)) (A₀ (j+i))

def Middle (N m h : ℕ) (Q₀ A₀ : ℕ → ℕ) (j : ℕ) :=
  Obstruction N m h (fun t => Q₀ (j+(3+t))) (fun t => A₀ (j+(3+t)))

def Hit (E : Finset (ℤ × ℤ)) (Q₀ A₀ : ℕ → ℕ) (j : ℕ) :=
  ∃ i,j≤ i ∧ i≤ j+2 ∧ ((Q₀ (i+1):ℤ)-Q₀ i,(A₀ (i+1):ℤ)-A₀ i)∈E

def Captures (N m h : ℕ) (D : Finset (Polynomial (ℤ[X]))) (E : Finset (ℤ × ℤ)) :=
  ∀ k Q₀ A₀,Run N k Q₀ A₀ → ∀ j,j+(m+7)≤ k →
    Q₀ (j+1)%3=2 → Q₀ (j+2)%3=2 → (∀ i< m+7,A₀ (j+i)%4=1) →
    Marked D Q₀ A₀ j → Hit E Q₀ A₀ j ∨ Middle N m h Q₀ A₀ j

theorem signed (m h n : ℕ) (u : 32≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),
      D.card^(12*h)≤ N → (∀ Y∈D,Bidegree n Y) →
      ∃ E : Finset (ℤ × ℤ),E.card^(6*h)≤ N^(6*h-1) ∧ Captures N m h D E := by
  filter_upwards [list (m+5) h n (by omega) u,eventually_ge_atTop 2] with N s v
  intro D b a
  obtain ⟨J,L,g,_,r⟩ := s D b a
  obtain ⟨E,t,y⟩ := SigmaAtlas.exceptional J
  refine ⟨E,(Nat.pow_le_pow_left t _).trans g,?_⟩
  intro k Q A w j l x z c f
  have e := w.part l
  obtain ⟨i,p,d⟩ := r _ _ e ⟨x,z⟩ f
  rcases d with d|d
  · have b := w.row (j+i+1) (by omega)
    exact .inl ⟨j+i,by omega,by omega,y _ _ _ _ d b.primeQ b.primeA (w.step (j+i) (by omega))⟩
  exact .inr (middle v u p e c d)

#print axioms signed
end
end SigmaShapeBounds

/-! A condition sufficient for the signed-difference problem. The first three equations can be chosen separately. The only additional test on the middle segment uses ordinary sizes and residues of primes. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}
variable {m : ℕ} {E' : Finset (ℤ × ℤ)}
open SigmaAtlas (Bidegree Residues)
open SigmaRigidPaths (OnAny)

def Concentration : Prop :=
  ∃ n m h K M : ℕ,32≤ h ∧ 0< K ∧
    ∀ N≥ M,∃ D : Finset (Polynomial (ℤ[X])),D.card^(12*h)≤ N ∧ (∀ Y∈D,Bidegree n Y) ∧
    ∀ a r : ℕ → ℕ,
      (∀ i ≤ K, (a i).Prime ∧ (r i).Prime ∧ a i ≠ r i ∧
        a i % 12 = 1 ∧ r i % 3 = 2 ∧ N < a i ∧ N < r i ∧ a i * r i^2 ≤ N^5) →
      (∀ i < K, a (i+1) * r (i+1)^2 + 1 = (a i+1) * (r i^2+r i+1)) →
      ∃ j,j+(m+7)≤ K ∧ Marked D r a j ∧ ¬Middle N m h r a j

theorem of_concentration (w : Concentration) : SigmaAtlas.H2 := by
  obtain ⟨n,m,h,K,M,u,p,f⟩ := w
  obtain ⟨T,y⟩ := eventually_atTop.mp (signed m h n u)
  refine ⟨K,6*h-1,max T M,p,by omega,?_⟩
  intro N z
  obtain ⟨D,g,d,s⟩ := f N (by omega)
  obtain ⟨E,b,e⟩ := y N (by omega) D g d
  refine ⟨E,by rwa [show 6*h-1+1=6*h by omega],?_⟩
  intro A Q a t
  obtain ⟨j,l,c,o⟩ := s A Q a t
  have v : Run N K Q A := by
    refine ⟨?_,t⟩
    intro i k
    obtain ⟨r,b,_,_,_,x,y,z⟩ := a i k
    exact ⟨b,r,y,x,z⟩
  have r (i) (k : i≤ K) := (a i k).2.2.2.2.1
  have h' (i) (k : i< m+7) : A (j+i)%4=1 := by
    have := (a (j+i) (by omega)).2.2.2.1
    omega
  obtain ⟨i,_,x,y⟩ := (e K Q A v j l (r _ (by omega)) (r _ (by omega)) h' c).resolve_right o
  exact ⟨i,by omega,y⟩

#print axioms of_concentration
end
end SigmaShapeBounds

/-! Tests that require only one small state or one change of base residue in a segment. The same list works for all starting positions. -/

namespace SigmaShapeBounds
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale)
open SigmaRigidPaths (Seen Follows Matches Rigid charts points Nonlinear Live)

variable {M N B n d k h i j q r p a b t u v K : ℕ}
variable {P Q R : ℚ[X]} {G H : ℤ[X]}
variable {S T U E V : Finset ℕ} {J : Finset (ℕ × ℕ)}
variable {f g : Frame} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
variable {Q₀ A₀ : ℕ → ℕ} {D : Finset (Polynomial (ℤ[X]))}
variable {m : ℕ} {E' : Finset (ℤ × ℤ)}
open SigmaAtlas (Bidegree Residues)
open SigmaRigidPaths (OnAny)

lemma below (w : Captures N m h D E') (z : Run N k Q₀ A₀) (l : j+(m+7)≤ k)
    (x : Q₀ (j+1)%3=2) (y : Q₀ (j+2)%3=2) (c : ∀ i< m+7,A₀ (j+i)%4=1)
    (a : Marked D Q₀ A₀ j) (t : i≤ m)
    (f : (A₀ (j+(3+i))*Q₀ (j+(3+i))^2)^h≤ N^(5*h-8)) :
    Hit E' Q₀ A₀ j ∨ Quartic N m h (fun t => Q₀ (j+(3+t))) (fun t => A₀ (j+(3+t))) := by
  rcases w k Q₀ A₀ z j l x y c a with u|u
  · exact .inl u
  exact .inr (Or.resolve_right u (fun b => (not_lt.mpr f) (b.1 i t).1))

theorem subquartic (n : 0< N) (w : Captures N m h D E') (z : Run N k Q₀ A₀) (l : j+(m+7)≤ k)
    (x : Q₀ (j+1)%3=2) (y : Q₀ (j+2)%3=2) (c : ∀ i< m+7,A₀ (j+i)%4=1)
    (a : Marked D Q₀ A₀ j) (t : i≤ m)
    (f : (A₀ (j+(3+i))*Q₀ (j+(3+i))^2)^h≤ N^(4*h-8)) :
    Hit E' Q₀ A₀ j := by
  have d := below w z l x y c a t (f.trans (Nat.pow_le_pow_right n (by omega)))
  exact d.resolve_right fun u => (not_lt.mpr f) (u i t).2.1

theorem change_residue (w : Captures N m h D E') (z : Run N k Q₀ A₀) (l : j+(m+7)≤ k)
    (x : Q₀ (j+1)%3=2) (y : Q₀ (j+2)%3=2) (c : ∀ i< m+7,A₀ (j+i)%4=1)
    (a : Marked D Q₀ A₀ j) (t : i≤ m)
    (f : (A₀ (j+(3+i))*Q₀ (j+(3+i))^2)^h≤ N^(5*h-8)) (b : u≤ m)
    (r : Q₀ (j+(3+u))%4≠Q₀ (j+3)%4) :
    Hit E' Q₀ A₀ j :=
  (below w z l x y c a t f).resolve_right fun o => r (o u b).2.2

#print axioms below
#print axioms subquartic
#print axioms change_residue
end
end SigmaShapeBounds
