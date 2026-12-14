import SigmaTranslatedAll

/-! Exclude two consecutive quadratic bases directly from a single prime sample, by changing variables to each linear cofactor. The inverse-line calculation is shared with SigmaRigidPaths. -/

namespace SigmaLongPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaTurning (Model Link)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

def invLine (P : ℚ[X]) := C (P.coeff 1)⁻¹*(X-C (P.coeff 0))

lemma inverse (w : P.natDegree=1) :
    P.comp (invLine P)=X ∧ (invLine P).comp P=X ∧ (invLine P).natDegree=1 := by
  have m : P.coeff 1≠0 := by
    rw [←w]
    exact leadingCoeff_ne_zero.mpr (SigmaTurning.nz_polynomial (by omega))
  have v (s : ℚ) : P.eval s=P.coeff 1*s+P.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one w.le,eval_add,eval_mul,eval_C,eval_X,eval_C]
  have y (s : ℚ) : (invLine P).eval s=(P.coeff 1)⁻¹*(s-P.coeff 0) := by
    simp [invLine]
  have j : P.comp (invLine P)=X := by
    apply Polynomial.funext
    intro s
    rw [eval_comp,v,y,eval_X,←mul_assoc,mul_inv_cancel₀ m,one_mul,sub_add_cancel]
  refine ⟨j,?_,?_⟩
  · apply Polynomial.funext
    intro s
    rw [eval_comp,y,v,eval_X,add_sub_cancel_right,←mul_assoc,inv_mul_cancel₀ m,one_mul]
  have h := congrArg natDegree j
  rwa [natDegree_comp,w,natDegree_X,one_mul] at h


def view (f : Frame) : Frame := (f.1.comp (invLine f.2),f.2.comp (invLine f.2))

lemma model (x : f.1.natDegree=2) (w : f.2.natDegree=1) :
    Model (view f) ∧ total (view f)=5 ∧ ¬SigmaTurning.Cubic (view f) := by
  have k : (view f).1.natDegree=2 := by rw [view,natDegree_comp,x,(inverse w).2.2,mul_one]
  have l : (view f).2=X := (inverse w).1
  refine ⟨.inr ⟨l,k⟩,?_,?_⟩
  · rw [total,k,l,natDegree_X]
  rintro ⟨-,e⟩
  rw [l,natDegree_X] at e
  omega

lemma seen (w : f.2.natDegree=1) (s : Record f t q a) :
    (invLine f.2).eval (a:ℚ)=t ∧ (view f).1.eval (a:ℚ)=q := by
  have h := congrArg (eval (t:ℚ)) (inverse w).2.1
  rw [eval_comp,s.2,eval_X] at h
  exact ⟨h,by rw [view,eval_comp,h,s.1]⟩

lemma change (x : f.2.natDegree=1) (y : g.2.natDegree=1)
    (w : start g=finish f) (s : Record f t q a) (v : Record g t r b) :
    Link (view f) (view g) a b := by
  have h : (start (view g)).comp g.2=start g := by
    simp only [start,view,mul_comp,pow_comp,comp_assoc,(inverse y).2.1,comp_X]
  refine ⟨g.2.comp (invLine f.2),?_,?_⟩
  · rw [←comp_assoc,h,w]
    simp only [finish,view,sub_comp,mul_comp,add_comp,pow_comp,one_comp]
  change eval (a:ℚ) (g.2.comp (invLine f.2))=_
  rw [eval_comp,(seen x s).1,v.2]

#print axioms inverse
#print axioms model
#print axioms seen
#print axioms change
end
end SigmaLongPaths

/-! Every quintic family carrying a prime sample in the prescribed box is regular. In particular the order of the two degree patterns is unrestricted in the final counting result. -/

namespace SigmaLongPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaTurning (Model Link)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

lemma root_bound (n : 0< N) (l : Row N q a) : q≤ N^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ n
  rw [show N*(N^2)^2=N^5 by ring]
  exact (Nat.mul_le_mul_right _ l.lowA.le).trans l.size

lemma good (w : Family 5 K Z) (h : i≤ K) : Good (Z i) := by
  have k := w.degree_eq i h
  have a := w.active i h
  unfold total at k
  unfold Good
  omega

theorem regular (n : 23≤ N) (w : Family 5 K Z) (p : Sample N K Z t) :
    Regular K Z := by
  refine ⟨fun _ h => good w h,w.step,?_⟩
  intro i e
  obtain ⟨q,a,d,u⟩ := p i e.le
  obtain ⟨r,b,_,v⟩ := p (i+1) e
  rcases good w e.le with h|⟨g,x⟩
  · exact .inl h.1
  rcases good w e with h|⟨k,y⟩
  · exact .inr h.1
  obtain ⟨m,o,h⟩ := model g x
  obtain ⟨l,_,z⟩ := model k y
  have t₀ := (seen x u).2
  have e₀ := (change x y (w.step i e) u v).cubic m l o (n.trans d.lowA.le)
    (by rw [t₀];exact_mod_cast d.primeQ.pos)
    (by rw [t₀];exact_mod_cast (root_bound (by omega) d).trans (Nat.pow_le_pow_left d.lowA.le 2))
  exact (e₀.elim h z).elim

#print axioms root_bound
#print axioms good
#print axioms regular
end
end SigmaLongPaths

/-! Keep both the integral substitution of SigmaIntegralPaths.weight and its original set of retained samples. The two must use exactly the same coordinates. -/

namespace SigmaLongPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaTurning (Model Link)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

theorem joint (p : 0< d) (w : Family d K Z) (a : Realized N K Z S)
    (c : 2^d≤ T.card) (k : Kept (start (Z 0)) S T u v) :
    ∃ L : ℤ,L≠0 ∧ L.natAbs*T.card^d≤ SigmaLattice.cost d*N^5 ∧ IntegralPath K (fun i => adjust u v (Z i)) L := by
  obtain ⟨F,e⟩ := k.integral
  have m : Models F (within (start (Z 0)) u v) := e
  have g := m.degree
  rw [within_deg _ _ k.pos,w.degree_start] at g
  have h : SigmaLattice.RangeBound F T 1 (N^5) := by
    intro i j
    obtain ⟨_,x,r,b⟩ := SigmaIntegralPaths.initial a (k.from_set i j)
    have y : (within (start (Z 0)) u v).eval (i:ℚ)=((x:ℤ):ℚ) := by
      rw [within_eval,r,Int.cast_natCast]
    rw [m.one.eval y,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,one_mul,one_mul]
    exact b
  have o := SigmaLattice.volume g c h
  rw [one_mul] at o
  have b : d≤ T.card := (Nat.lt_two_pow_self (n:=d)).le.trans c
  refine ⟨F.leadingCoeff,?_,o,SigmaIntegralPaths.integral_path w a b k m.lc⟩
  exact leadingCoeff_ne_zero.mpr (by intro r;rw [r,natDegree_zero] at g;omega)

lemma adjust_family (w : Family d K Z) (u : ℕ) (l : 0< v) :
    Family d K (fun i => adjust u v (Z i)) := by
  refine ⟨w.change u l,?_⟩
  intro i h
  simpa only [adjust,total,within_deg _ _ l] using w.degree_eq i h

lemma adjust_samples (a : Realized N K Z S) (k : Kept (start (Z 0)) S T u v)
    (l : t∈T) : Sample N K (fun i => adjust u v (Z i)) t := by
  intro i h
  obtain ⟨q,p,r,x,y⟩ := (a _ (k.from_set t l)).2 i h
  exact ⟨q,p,r,by simp only [Record,adjust,within_eval,x,y,and_self]⟩

lemma many (n : 0< N) (z : 3≤ h) (p : N^(h-1)< S.card^h)
    (e : S.card^(5*(2*h))≤ N*T.card^(5*(2*h))) : N< T.card^2 := by
  apply (Nat.pow_lt_pow_iff_left (show 5*h≠0 by omega)).mp
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le N)
  rw [←pow_succ',←pow_mul,show 2*(5*h)=5*(2*h) by ring]
  apply lt_of_lt_of_le _ e
  rw [show 5*(2*h)=h*10 by ring,pow_mul S.card]
  apply lt_of_le_of_lt _ ((Nat.pow_lt_pow_iff_left (by decide : 10≠0)).mpr p)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right n (by omega)

#print axioms joint
#print axioms adjust_family
#print axioms adjust_samples
#print axioms many
end
end SigmaLongPaths

/-! For each fixed density threshold, obtain one integral path with the same length and a small leading coefficient while retaining more than the square root of N samples. -/

namespace SigmaLongPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaTurning (Model Link)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

lemma lead_small (h₀ : 3≤ h) (g : L≠0)
    (p : N^(h-1)< S.card^h) (e : (L.natAbs*S.card^5)^h≤ N^(5*h+1)) :
    L.natAbs^h< N^6 := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (N^((h-1)*5)))
  rw [←pow_add,show 6+(h-1)*5=h*5+1 by omega]
  rw [mul_pow,←pow_mul S.card,mul_comm 5 h,pow_mul S.card] at e
  rw [pow_mul N]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    ((Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mpr p)
    (pow_pos (Int.natAbs_pos.mpr g) _)) e

theorem selection (h : ℕ) (h₀ : 3≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ K Z,Family 5 K Z → ∀ S : Finset ℕ,Realized N K Z S →
      N^(h-1)< S.card^h →
      ∃ Y : ℕ → Frame,∃ T : Finset ℕ,∃ L : ℤ,Regular K Y ∧ IntegralPath K Y L ∧
        L≠0 ∧ L.natAbs^h< N^6 ∧ N< T.card^2 ∧ ∀ t∈T,Sample N K Y t := by
  filter_upwards [SigmaIntegralPaths.keep 5 (5*(2*h)) (by decide) (by omega),
    eventually_ge_atTop (SigmaLattice.cost 5^(2*h)),eventually_ge_atTop 23,
    eventually_ge_atTop ((2^5)^(5*(2*h)))] with N c w n r
  intro K Z y S a p
  have s : ¬S.card^(5*(2*h))≤ N*(2^5)^(5*(2*h)) :=
    fun v => (not_le.mpr p) (SigmaIntegralPaths.sparse (by omega) (by decide : 1≤5) r v)
  have j : 5< S.card := by
    by_contra! e
    exact s ((Nat.pow_le_pow_left (e.trans (by decide : 5≤2^5)) _).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have v (t) (k : t∈S) : t≤ N^2 ∧ SigmaLattice.IntegralAt (start (Z 0)) t := by
    obtain ⟨b,x,g,_⟩ := SigmaIntegralPaths.initial a k
    exact ⟨b,x,by simpa using g⟩
  obtain ⟨T,u,l,z,b⟩ := c _ y.degree_start S j v
  have i : 2^5≤ T.card := by
    by_contra! o
    exact s (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left o.le _)))
  obtain ⟨L,k,x,d⟩ := joint (by decide) y a i z
  have e := lead_small h₀ k p (SigmaIntegralPaths.original x b w)
  obtain ⟨t,m⟩ := card_pos.mp (show 0< T.card by omega)
  exact ⟨_,T,L,regular n (adjust_family y u z.pos) (adjust_samples a z m),d,k,e,
    many (by omega) h₀ p b,fun _ r₀ => adjust_samples a z r₀⟩

#print axioms lead_small
#print axioms selection
end
end SigmaLongPaths

/-! The length and the coefficient scale vary with N. Every sufficiently long quintic polynomial path has a power saving in the number of simultaneous prime samples. -/

namespace SigmaLongPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaTurning (Model Link)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

set_option exponentiation.threshold 512 in
lemma enough (w : SigmaLocalShape.Chain K B Z L) (p : 500≤ k)
    (x : B^k≤ N) (y : N^130≤ K^k) (a : ∀ t∈T,Sample N K Z t) :
    T.card^2≤ N := by
  have z := w.two
  have l : B^130≤ K := by
    apply (Nat.pow_le_pow_iff_left (show k≠0 by omega)).mp
    rw [←pow_mul,mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left x _).trans y
  have g : 0< B := by omega
  have s : B^68≤ N := (Nat.pow_le_pow_right g (show 68≤ k by omega)).trans x
  apply (Nat.pow_le_pow_left (SigmaTranslated.small w l s a).le _).trans
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right g (show 250*2≤ k from p)).trans x

lemma scale (l : L≠0) : Bound (2*L.natAbs^3) L := by
  have p := Int.natAbs_pos.mpr l
  have q := Nat.le_self_pow (by decide : (3:ℕ)≠0) L.natAbs
  refine ⟨by omega,l,by omega,?_⟩
  rw [mul_pow,←pow_mul]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right p (by decide))

theorem long (k : ℕ) (p : 500≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k → ∀ Z,Family 5 K Z →
      ∀ S : Finset ℕ,Realized N K Z S → S.card^(19*k)≤ N^(19*k-1) := by
  filter_upwards [selection (19*k) (by omega),eventually_ge_atTop ((2^k)^19)] with N h n
  intro K x Z w S a
  by_contra! g
  obtain ⟨Y,T,L,r,t,l,e,d,b⟩ := h K Z w S a g
  exact d.not_ge (enough ⟨r,scale l,t⟩ p (SigmaSmallSteps.budget n e) x b)

#print axioms enough
#print axioms scale
#print axioms long
end
end SigmaLongPaths

/-! Aggregate arbitrary observations of realized inputs over a growing list of paths. The size bound uses a maximum fibre, so it is independent of the choice of observation. -/

namespace SigmaLongPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaTurning (Model Link)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

def points (N K : ℕ) (Z : ℕ → Frame) :=
  (range (N^2+1)).filter (Sample N K Z)

lemma points_iff : t∈points N K Z ↔ t≤ N^2 ∧ Sample N K Z t := by
  rw [points,mem_filter,mem_range,Nat.lt_succ_iff]

variable {W : Finset (ℕ → Frame)} {ι : Type*}

theorem collect (k : ℕ) (p : 500≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ W : Finset (ℕ → Frame),W.card^(38*k)≤ N → (∀ Z∈W,Family 5 K Z) →
      ∀ F : (ℕ → Frame) → ℕ → ι,∃ E : Finset ι,E.card^(38*k)≤ N^(38*k-1) ∧
        ∀ Z∈W,∀ t≤ N^2,Sample N K Z t → F Z t∈E := by
  filter_upwards [long k p] with N y
  intro K x W m s F
  let A := fun Z => (points N K Z).image (F Z)
  refine ⟨W.biUnion A,?_,fun Z r t v z => mem_biUnion.mpr
    ⟨Z,r,mem_image.mpr ⟨t,points_iff.mpr ⟨v,z⟩,rfl⟩⟩⟩
  rcases W.eq_empty_or_nonempty with rfl|h
  · simp [show 38*k≠0 by omega]
  obtain ⟨Z,r,e⟩ := exists_max_image W (fun Z => (A Z).card) h
  have b := y K x Z (s Z r) (points N K Z) (fun _ a => points_iff.mp a)
  have g := card_biUnion_le_card_mul W A _ e
  apply (Nat.pow_le_pow_left (g.trans (Nat.mul_le_mul_left _ card_image_le)) _).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul m (le_refl _)).trans
  rw [show 38*k=19*k*2 by ring,pow_mul (points N K Z).card]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 2)).trans
  rw [←pow_mul,←pow_succ',show (19*k-1)*2+1=19*k*2-1 by omega]

#print axioms points_iff
#print axioms collect
end
end SigmaLongPaths

/-! A single list of signed differences contains the first edge of every prime chain represented by any path in the list. The length hypothesis still grows with N. -/

namespace SigmaLongPaths
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaIntegralPaths (Kept within_deg within_eval)
open SigmaTurning (Model Link)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {H : ℕ}

open SigmaTurning (pick)

def edge (Z : ℕ → Frame) (t : ℕ) : ℤ × ℤ :=
  ((pick (Z 1) t).1-(pick (Z 0) t).1,(pick (Z 1) t).2-(pick (Z 0) t).2)

theorem first_edges (k : ℕ) (p : 500≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ W : Finset (ℕ → Frame),W.card^(38*k)≤ N → (∀ Z∈W,Family 5 K Z) →
      ∃ E : Finset (ℤ × ℤ),E.card^(38*k)≤ N^(38*k-1) ∧
        ∀ Q A : ℕ → ℕ,(∀ i≤ K,Row N (Q i) (A i)) →
        (∃ Z∈W,∃ t≤ N^2,∀ i≤ K,Record (Z i) t (Q i) (A i)) →
          ((Q 1:ℤ)-Q 0,(A 1:ℤ)-A 0)∈E := by
  filter_upwards [collect (ι:=ℤ × ℤ) k p,eventually_ge_atTop 1] with N y n
  intro K x W m s
  have h : 1≤ K := by
    by_contra! d
    have z := Nat.one_le_pow 130 N n
    rw [show K=0 by omega,zero_pow (by omega : k≠0)] at x
    omega
  obtain ⟨E,l,b⟩ := y K x W m s edge
  refine ⟨E,l,?_⟩
  rintro Q A w ⟨Z,r,t,g,e⟩
  have a := b Z r t g (fun i o => ⟨_,_,w i o,e i o⟩)
  simpa only [edge,(e 0 (Nat.zero_le _)).pick_eq,(e 1 h).pick_eq] using a

#print axioms first_edges
end
end SigmaLongPaths
