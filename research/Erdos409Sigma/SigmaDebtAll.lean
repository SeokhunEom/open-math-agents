import SigmaProgressionAll

/-! Large square divisors of an affine step and the extra factor of three along a forced continuation. -/

namespace SigmaDebt
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaProgression (Spotted progression)

variable {N p q r s a b c i j k m h n t u v w x y D H : ℕ}
variable {T S : Finset ℕ} {X : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

def Good (u : ℕ) := ∀ p : ℕ, p.Prime → p%3=2 → p.Coprime u

lemma phi_good (q : ℕ) : Good (phi q) := fun _ p t => disjoint p t q

lemma Good.mul (f : Good u) (g : Good v) : Good (u*v) :=
  fun _ p t => (f _ p t).mul_right (g _ p t)

lemma Good.of_dvd (f : Good u) (g : v∣u) : Good v :=
  fun _ p t => (f _ p t).of_dvd_right g

lemma Good.third (f : Good u) (z : q.Prime) (l : 3< q) (d : q∣u) : 3∣phi q := by
  have a : q%3≠2 := fun h => (z.coprime_iff_not_dvd.mp (f _ z h)) d
  have b : q%3≠0 := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three z).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  have c : q%3=1 := by omega
  rw [Nat.dvd_iff_mod_eq_zero,phi,sq,Nat.add_mod,Nat.add_mod (q*q),Nat.mul_mod,c]

lemma forced (n : 3≤ N) (e : 0< u) (c : u≤ N^5) (l : N^2≤ w) (g : w∣u)
    (hp : p.Prime) (hq : q.Prime) (ap : N< p) (aq : N< q)
    (bp : p.Coprime w) (bq : q.Coprime w) (dp : p^2∣u) (dq : q^2∣u) : p=q := by
  by_contra z
  have x := ((Nat.coprime_primes hp hq).mpr z).pow_left 2 |>.pow_right 2
  have y := ((bp.pow_left 2).mul_left (bq.pow_left 2)).mul_dvd_of_dvd_of_dvd
    (x.mul_dvd_of_dvd_of_dvd dp dq) g
  have f : N^6≤ p^2*q^2*w := by
    rw [show N^6=N^2*N^2*N^2 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ap.le 2)
      (Nat.pow_le_pow_left aq.le 2)) l
  exact (Nat.pow_lt_pow_right (by omega : 1< N) (by decide : 5<6)).not_ge
    (f.trans ((Nat.le_of_dvd e y).trans c))

lemma advance (n : 3≤ N) (x : N< q) (p : q.Prime) (d : q^2∣u) (f : Good u)
    (t : 3^i∣u) :
    Good (u/q^2*phi q) ∧ 3^(i+1)∣u/q^2*phi q := by
  have l := Nat.div_dvd_of_dvd d
  have a := f.third p (by omega) ((dvd_pow_self q (by decide : 2≠0)).trans d)
  have b : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three p).mpr (by omega)
  have v : 3^i∣u/q^2 := ((b.pow_left i).pow_right 2).dvd_of_dvd_mul_left
    (by rwa [Nat.mul_div_cancel' d])
  rw [pow_succ]
  exact ⟨(f.of_dvd l).mul (phi_good _),Nat.mul_dvd_mul v a⟩

#print axioms forced
#print axioms advance
end
end SigmaDebt

/-! Move an arbitrary finite affine sample to its first index. Prime squares dividing just one power of the slope give at most one sample each. -/

namespace SigmaDebt
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaProgression (Spotted progression)

variable {N p q r s a b c i j k m h n t u v w x y D H : ℕ}
variable {T S : Finset ℕ} {X : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

structure Window (N u : ℕ) (X : ℕ → ℕ) (T : Finset ℕ) : Prop where
  slope : 0< u
  pos : ∀ i∈T,0< X i
  cap : ∀ i∈T,X i≤ N^5
  narrow : ∀ i∈T,i≤ N
  shift : ∀ i∈T,∀ j∈T,i≤ j → X j=X i+u*(j-i)

def Sparse (N h : ℕ) :=
  ∀ x u : ℕ, 0< u → ∀ T : Finset ℕ,
    (∀ i∈T,i≤ N ∧ 0< x+u*i ∧ x+u*i≤ N^5 ∧ Spotted u N (x+u*i)) → T.card^h≤ N

lemma Window.limit (f : Window N u X T) (c : 1< T.card) : u≤ N^5 := by
  have a (i) (s : i∈T) (j) (t : j∈T) (l : i< j) : u≤ N^5 := by
    have b := Nat.mul_le_mul_left u (show 1≤ j-i by omega)
    rw [Nat.mul_one] at b
    have x := f.shift _ s _ t l.le
    have y := f.cap _ t
    omega
  obtain ⟨i,l,j,v,m⟩ := Finset.one_lt_card.mp c
  rcases lt_or_gt_of_ne m with g|g
  · exact a _ l _ v g
  exact a _ v _ l g

lemma Window.single (f : Window N u X T) (l : N< p) (a : p.Prime)
    (c : ¬p^2∣u) (v : i∈T) (z : j∈T) (g : p^2∣X i) (e : p^2∣X j) : i=j := by
  wlog b : i≤ j generalizing i j
  · exact (this z v e g (by omega)).symm
  by_contra s
  have y := f.narrow _ z
  have r : ¬p∣j-i := fun w => by have := Nat.le_of_dvd (by omega : 0< j-i) w;omega
  have d := (a.coprime_iff_not_dvd.mpr r).pow_left 2
  apply c
  apply d.dvd_of_dvd_mul_right
  rw [Nat.dvd_add_iff_right g,←f.shift i v j z b]
  exact e

lemma Window.hits (f : Window N u X T) (s : S⊆T) (r : Sparse N h) (p : 0< h)
    (g : ∀ i∈S,Spotted u N (X i)) : S.card^h≤ N := by
  rcases S.eq_empty_or_nonempty with rfl|w
  · simp [zero_pow p.ne']
  let a := S.min' w
  have v : a∈S := S.min'_mem w
  have l : ∀ i∈S,a≤ i := fun _ t => min'_le S _ t
  have e : Set.InjOn (fun i => i-a) S := by
    intro i hi j hj eq
    change i-a=j-a at eq
    have := l _ hi
    have := l _ hj
    omega
  rw [←card_image_iff.mpr e]
  apply r (X a) u f.slope
  intro i q
  obtain ⟨j,y,rfl⟩ := mem_image.mp q
  rw [←f.shift _ (s v) _ (s y) (l _ y)]
  exact ⟨(Nat.sub_le ..).trans (f.narrow _ (s y)),f.pos _ (s y),f.cap _ (s y),g _ y⟩

#print axioms Window.limit
#print axioms Window.single
#print axioms Window.hits
end
end SigmaDebt

/-! The exceptions to a forced base are sparse. Count the primes dividing the affine step using the uniform divisor bound. -/

namespace SigmaDebt
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaProgression (Spotted progression)

variable {N p q r s a b c i j k m h n t u v w x y D H : ℕ}
variable {T S : Finset ℕ} {X : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

def keep (P : ℕ → ℕ) (u : ℕ) (T : Finset ℕ) := T.filter fun i => P i^2∣u

lemma keep_iff {P : ℕ → ℕ} : i∈keep P u T ↔ i∈T ∧ P i^2∣u := mem_filter

lemma Window.split (f : Window N u X T) (b : u≤ N^5)
    (P : ℕ → ℕ) (g : ∀ i∈T,(P i).Prime ∧ N< P i ∧ P i^2∣X i)
    (r : Sparse N h) (p : 0< h) :
    T.card≤(keep P u T).card+(env N^2+Nat.nthRoot h N) := by
  let V := T.filter (fun i => P i∣u ∧ ¬P i^2∣u)
  let Y := T.filter (fun i => ¬P i∣u)
  have q : Y.card≤ Nat.nthRoot h N := by
    apply (Nat.le_nthRoot_iff p.ne').mpr
    apply f.hits (filter_subset _ _) r p
    intro i v
    obtain ⟨t,y⟩ := mem_filter.mp v
    obtain ⟨a,c,d⟩ := g _ t
    exact ⟨_,a,c,a.coprime_iff_not_dvd.mpr y,d⟩
  have z : V.card≤ env N^2 := by
    have inj : Set.InjOn P V := by
      intro i l j m e
      obtain ⟨t,_,s⟩ := mem_filter.mp l
      obtain ⟨a,c,d⟩ := g _ t
      have w := (mem_filter.mp m).1
      exact f.single c a s t w d (e.symm ▸ (g j w).2.2)
    rw [←card_image_iff.mpr inj]
    apply le_trans _ ((Nat.le_self_pow (by decide : 2≠0) _).trans (small b))
    apply card_le_card
    intro y v
    obtain ⟨i,w,rfl⟩ := mem_image.mp v
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp w).2.1,f.slope.ne'⟩
  have c : T⊆keep P u T ∪ (V∪Y) := by
    intro i t
    by_cases d : P i^2∣u
    · exact mem_union_left _ (keep_iff.mpr ⟨t,d⟩)
    apply mem_union_right
    by_cases e : P i∣u
    · exact mem_union_left _ (mem_filter.mpr ⟨t,e,d⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨t,e⟩)
  exact (card_le_card c).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add z q)) _))

#print axioms Window.split
end
end SigmaDebt

/-! Rows in a surviving family have the same base. Passing to the following row preserves the affine description. -/

namespace SigmaDebt
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaProgression (Spotted progression)

variable {N p q r s a b c i j k m h n t u v w x y D H : ℕ}
variable {T S : Finset ℕ} {X : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

def value (Q A : ℕ → ℕ → ℕ) (j : ℕ) := A j 0*(Q j 0)^2
def tail (Q : ℕ → ℕ → ℕ) (j i : ℕ) := Q j (i+1)

structure Chain (N w k : ℕ) (Q A : ℕ → ℕ → ℕ) (T : Finset ℕ) : Prop where
  cop : ∀ j∈T,(Q j 0).Coprime w
  step : ∀ j∈T,∀ i< k,Step N (Q j i) (A j i) (Q j (i+1)) (A j (i+1))

lemma Chain.tail (f : Chain N w (k+1) Q A T) (g : S⊆T) (c : ∀ j∈S,Q j 0=q) :
    Chain N (phi q) k (tail Q) (tail A) S := by
  constructor
  · intro j e
    rw [←c j e]
    exact (f.step j (g e) 0 (by omega)).unit_b.2.symm
  intro j e i l
  exact f.step j (g e) (i+1) (by omega)

lemma transfer (a : Step N q x p y) (b : Step N q v r w) (l : q^2∣u)
    (e : v*q^2=x*q^2+u*m) : w*r^2=y*p^2+u/q^2*phi q*m := by
  have s : v=x+u/q^2*m := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos a.src.qp.pos 2)
    rw [e,add_mul,mul_right_comm (u/q^2),Nat.div_mul_cancel l]
  have t := b.eq
  rw [s] at t
  linear_combination t - a.eq

lemma Window.tail (f : Window N u (value Q A) T) (a : Chain N w (k+1) Q A T)
    (g : S⊆T) (c : ∀ j∈S,Q j 0=q) (d : q^2∣u) :
    Window N (u/q^2*phi q) (value (tail Q) (tail A)) S := by
  have z : 0< u/q^2 := Nat.pos_of_mul_pos_left (show 0< q^2*(u/q^2) by rw [Nat.mul_div_cancel' d];exact f.slope)
  have h (i) (v : i∈S) : Step N q (A i 0) (Q i 1) (A i 1) := by
    rw [←c i v]
    exact a.step _ (g v) 0 (by omega)
  refine ⟨Nat.mul_pos z (Nat.succ_pos _),?_,fun i t => (h _ t).dst.cap,
    fun i t => f.narrow _ (g t),?_⟩
  · intro i e
    exact Nat.mul_pos (h _ e).dst.ap.pos (pow_pos (h _ e).dst.qp.pos 2)
  intro i v j e l
  apply transfer (h _ v) (h _ e) d
  have s := f.shift _ (g v) _ (g e) l
  unfold value at s
  rwa [c _ v,c _ e] at s

#print axioms Chain.tail
#print axioms transfer
#print axioms Window.tail
end
end SigmaDebt

/-! At most one large class continues from each row. Its affine step has an increasing power of three, so the count of exceptional indices adds over the rows. -/

namespace SigmaDebt
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaProgression (Spotted progression)

variable {N p q r s a b c i j k m h n t u v w x y D H : ℕ}
variable {T S : Finset ℕ} {X : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

theorem peel (n : 3≤ N) (b : Sparse N h) (p : 0< h)
    (f : Window N u (value Q A) T) (a : Chain N w k Q A T)
    (g : Good u) (d : w∣u) (l : N^2≤ w) (t : 3^i∣u) (m : N^5<3^(i+k)) :
    T.card≤1+k*(env N^2+Nat.nthRoot h N) := by
  induction k generalizing i u w T Q A with
  | zero =>
    simp only [zero_mul,add_zero] at m ⊢
    by_contra! c
    exact m.not_ge ((Nat.le_of_dvd f.slope t).trans (f.limit c))
  | succ k ih =>
    by_cases e : T.card≤1
    · omega
    have y := f.limit (lt_of_not_ge e)
    let P := fun j => Q j 0
    have u₀ (j) (v : j∈T) := (a.step j v 0 (by omega)).src
    have row (j) (v : j∈T) : (P j).Prime ∧ N< P j ∧ P j^2∣value Q A j :=
      ⟨(u₀ _ v).qp,(u₀ _ v).lq,Nat.dvd_mul_left ..⟩
    have cost := f.split y P row b p
    let S := keep P u T
    suffices x : S.card≤1+k*(env N^2+Nat.nthRoot h N) by
      change T.card≤ S.card+_ at cost
      rw [Nat.succ_mul]
      omega
    rcases S.eq_empty_or_nonempty with z|⟨j,c⟩
    · simp [z]
    obtain ⟨v,s⟩ := keep_iff.mp c
    have sub : S⊆T := filter_subset _ _
    have q := u₀ _ v
    have same (i) (r : i∈S) : Q i 0=P j := by
      obtain ⟨v',s'⟩ := keep_iff.mp r
      have a' := u₀ _ v'
      exact forced n f.slope y l d a'.qp q.qp a'.lq q.lq (a.cop _ v') (a.cop _ v) s' s
    obtain ⟨g',t'⟩ := advance n q.lq q.qp s g t
    have l' : N^2≤ phi (P j) :=
      (Nat.pow_le_pow_left (row _ v).2.1.le 2).trans (by unfold phi;omega)
    exact ih (f.tail a sub same s) (a.tail sub same) g' (Nat.dvd_mul_left ..) l' t'
      (by rwa [show i+1+k=i+k.succ by omega])

#print axioms peel
end
end SigmaDebt

/-! A logarithmic number of transitions suffices at every prescribed saving exponent. -/

namespace SigmaDebt
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaProgression (Spotted progression)

variable {N p q r s a b c i j k m h n t u v w x y D H : ℕ}
variable {T S : Finset ℕ} {X : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

def depth (N : ℕ) := (Nat.log 3 (N^5)).succ

lemma depth_bound (p : 0< N) : depth N≤ env N^2 := by
  have y := small (N:=N) (Nat.pow_log_le_self 3 (pow_pos p 5).ne')
  rw [Nat.divisors_prime_pow Nat.prime_three,card_map,card_range] at y
  exact (Nat.le_self_pow (by decide : 2≠0) _).trans y

lemma count (n : 3≤ N) (p : 0< H) (b : Sparse N (2*H)) (v : (13*env N^2)^(2*H)≤ N)
    (f : Window N u (value Q A) T) (a : Chain N w (depth N) Q A T)
    (g : Good u) (d : w∣u) (l : N^2≤ w) : T.card^H≤ N := by
  have e : 0<2*H := by omega
  have x := peel (i:=0) n b e f a g d l (by simp) (by
    rw [zero_add]
    exact Nat.lt_pow_succ_log_self (by decide) _)
  let B := Nat.nthRoot (2*H) N
  have y : 13*env N^2≤ B := (Nat.le_nthRoot_iff e.ne').mpr v
  have z := depth_bound (by omega : 0< N)
  have w := env_one (by omega : 0< N)
  have z₁ : 1+depth N*(env N^2+B)≤ B^2 := by
    have i : 2*depth N+1≤ B := by omega
    have j : env N^2+B≤2*B := by omega
    have k := Nat.mul_le_mul_left (depth N) j
    have l' := Nat.mul_le_mul_right B i
    nlinarith
  apply (Nat.pow_le_pow_left (x.trans z₁) H).trans
  rw [←pow_mul]
  exact Nat.pow_nthRoot_le (Or.inl e.ne')

lemma scale (H : ℕ) (p : 0< H) :
    ∀ᶠ N : ℕ in atTop, 3≤ N ∧ Sparse N (2*H) ∧ (13*env N^2)^(2*H)≤ N := by
  obtain ⟨L,r⟩ := progression 5 (2*H) (by decide) (by omega)
  obtain ⟨M,s⟩ := slow (2*H) (by omega)
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop L,eventually_ge_atTop M] with N a b c
  exact ⟨a,r N b,s N c⟩

#print axioms depth_bound
#print axioms count
#print axioms scale
end
end SigmaDebt

/-! Two prescribed consecutive bases make the third state affine in an index of width at most N. The first transition already supplies all the required coprimality. -/

namespace SigmaDebt
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaProgression (Spotted progression)

variable {N p q r s a b c i j k m h n t u v w x y D H : ℕ}
variable {T S : Finset ℕ} {X : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

def Begin (N q a r b : ℕ) (Y C : ℕ → ℕ) :=
  Step N q a r b ∧ Step N r b (Y 0) (C 0) ∧
    ∀ i< depth N, Step N (Y i) (C i) (Y (i+1)) (C (i+1))

def Possible (N q r a : ℕ) := ∃ b Y C, Begin N q a r b Y C

lemma residue (f : Step N q a r b) (g : Step N q x r y) (l : a≤ x) :
    ∃ i≤ N,x=a+r^2*i := by
  have m := Link.back (show Link q r a b from f.eq) (show Link q r x y from g.eq)
    (show b ≡ y [MOD 1] by rw [Nat.ModEq];omega)
    (by simpa using f.unit_b.2.symm.pow_left 2)
  rw [one_mul] at m
  obtain ⟨j,d⟩ := (Nat.modEq_iff_dvd' l).mp m
  refine ⟨j,?_,by omega⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos f.dst.qp.pos 2)
  have t : N^3≤ r^2*N := by
    rw [show N^3=N^2*N by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left f.dst.lq.le 2)
  have := g.src.other.trans t
  omega

lemma steps (f : Step N q (a+r^2*i) r b) (g : Step N q (a+r^2*j) r y)
    (l : i≤ j) (e : Step N r b p c) (z : Step N r y t v) :
    v*t^2=c*p^2+phi q*phi r*(j-i) := by
  have u : y=b+phi q*(j-i) := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos f.dst.qp.pos 2)
    have y₁ := g.eq
    rw [show j=i+(j-i) by omega] at y₁
    linear_combination y₁ - f.eq
  have d := z.eq
  rw [u] at d
  linear_combination d - e.eq

lemma entries {B : ℕ → ℕ} (f : ∀ j∈T,Begin N q (a+r^2*j) r (B j) (Q j) (A j))
    (l : ∀ j∈T,j≤ N) : Window N (phi q*phi r) (value Q A) T ∧ Chain N (phi r) (depth N) Q A T := by
  have d (i) (z : i∈T) := (f i z).2.1.dst
  refine ⟨⟨Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),?_,fun i z => (d i z).cap,l,?_⟩,
    ⟨fun i z => (f i z).2.1.unit_b.2.symm,fun i z => (f i z).2.2⟩⟩
  · intro i z
    exact Nat.mul_pos (d i z).ap.pos (pow_pos (d i z).qp.pos 2)
  intro i v j w u
  exact steps (f i v).1 (f j w).1 u (f i v).2.1 (f j w).2.1

#print axioms residue
#print axioms steps
#print axioms entries
end
end SigmaDebt

/-! A pair of consecutive bases has subpower multiplicity across all sufficiently long runs, without congruence restrictions. -/

namespace SigmaDebt
noncomputable section
open Filter Finset
open scoped Classical
open SigmaThreeMin
open SigmaProgression (Spotted progression)

variable {N p q r s a b c i j k m h n t u v w x y D H : ℕ}
variable {T S : Finset ℕ} {X : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}

def Starts (N q r : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∀ a,Possible N q r a → (q,a)∈S

theorem pairs (H : ℕ) (p : 0< H) :
    ∀ᶠ N : ℕ in atTop,∀ q r,∃ S : Finset (ℕ × ℕ),S.card^H≤ N ∧ Starts N q r S := by
  filter_upwards [scale H p] with N y
  obtain ⟨n,h,v⟩ := y
  intro q r
  by_cases c : ∃ a,Possible N q r a
  · let a := Nat.find c
    obtain ⟨b,Y,C,x⟩ := Nat.find_spec c
    let T := (range (N+1)).filter fun j => Possible N q r (a+r^2*j)
    have w (j) (s : j∈T) : ∃ b Y C,Begin N q (a+r^2*j) r b Y C := (mem_filter.mp s).2
    choose! B Q A g using w
    have l (i) (s : i∈T) : i≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp s).1)
    obtain ⟨f,u⟩ := entries g l
    have d : N^2≤ phi r :=
      (Nat.pow_le_pow_left x.1.dst.lq.le 2).trans (by unfold phi;omega)
    have z := count n p h v f u ((phi_good q).mul (phi_good r)) (Nat.dvd_mul_left ..) d
    refine ⟨T.image (fun j => (q,a+r^2*j)),(Nat.pow_le_pow_left card_image_le _).trans z,?_⟩
    intro m e
    obtain ⟨v,U,V,w⟩ := e
    obtain ⟨i,b,t⟩ := residue x.1 w.1 (Nat.find_min' c ⟨v,U,V,w⟩)
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · rw [←t]
      exact ⟨v,U,V,w⟩
    exact Prod.ext rfl t.symm
  exact ⟨∅,by simp [zero_pow p.ne'],fun a v => (c ⟨a,v⟩).elim⟩

theorem adjacent (H : ℕ) (p : 0< H) :
    ∀ᶠ N : ℕ in atTop,∀ q r,∃ S : Finset (ℕ × ℕ),S.card^H≤ N ∧
      ∀ Q A : ℕ → ℕ,
        (∀ i< Nat.log 3 (N^5)+3,Step N (Q i) (A i) (Q (i+1)) (A (i+1))) →
        Q 0=q → Q 1=r → (Q 0,A 0)∈S := by
  filter_upwards [pairs H p] with N f
  intro q r
  obtain ⟨S,v,w⟩ := f q r
  refine ⟨S,v,?_⟩
  rintro Q A g rfl rfl
  apply w
  refine ⟨A 1,fun i => Q (i+2),fun i => A (i+2),g 0 (by omega),g 1 (by omega),?_⟩
  intro i e
  unfold depth at e
  exact g (i+2) (by omega)

#print axioms pairs
#print axioms adjacent
end
end SigmaDebt
