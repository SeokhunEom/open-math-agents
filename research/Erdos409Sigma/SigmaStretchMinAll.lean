import SigmaRankAll

/-! A strict comparison for the logarithmic derivative of the square of the slope divided by the state. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (δ : Derivation ℚ K K) {q a x y : K}

def mass (x : K) := (δ x)^2/x
def indexAt (x : K) := δ (mass δ x)/mass δ x

lemma mass_pos (hx : 0 < x) (p : 0 < δ x) : 0 < mass δ x :=
  div_pos (pow_pos p _) hx

lemma step_index {l c : K} (hx : 0 < x) (p : 0 < δ x) (hy : 0 < y)
    (r : 0 < δ y) (h : 0 < l) (k : 0 < c) (u : δ l=0) (v : δ c=0)
    (e : mass δ y = l*(1-c/y)*mass δ x) :
    indexAt δ x < indexAt δ y := by
  have m := mass_pos δ hx p
  have n := mass_pos δ hy r
  have z : δ (1-c/y)=c*δ y/y^2 := by
    rw [map_sub,δ.map_one_eq_zero,δ.leibniz_div,v]
    simp only [smul_eq_mul]
    ring
  unfold indexAt
  rw [div_lt_div_iff₀ m n,e,δ.leibniz,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,u,z]
  have w : 0 < l*(c*δ y/y^2)*mass δ x^2 := by positivity
  linear_combination w

#print axioms mass_pos
#print axioms step_index
end
end SigmaStretchMin

/-! Rates in each of the two types of rows. Exactly one of the two primes is held fixed. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (δ : Derivation ℚ K K) {q a x y : K}

def rise (q a : K) := (a+1)*(q^2+q+1)-1

lemma rise_pos (h : 0 < q) (g : 0 < a) : 0 < rise q a := by
  unfold rise
  have e : (a+1)*(q^2+q+1)-1=a*(q^2+q+1)+q*(q+1) := by ring
  rw [e]
  positivity

lemma da_zero (u : δ a=0) : δ (a*q^2)=2*a*q*δ q := by
  simp only [δ.leibniz,δ.leibniz_pow,u,nsmul_eq_mul,smul_eq_mul]
  norm_num
  ring

lemma da_rise (u : δ a=0) : δ (rise q a)=(a+1)*(2*q+1)*δ q := by
  simp only [rise,map_sub,map_add,δ.map_one_eq_zero,δ.leibniz,δ.leibniz_pow,u,nsmul_eq_mul,smul_eq_mul]
  norm_num
  ring

lemma dq_zero (u : δ q=0) : δ (a*q^2)=q^2*δ a := by
  simp [δ.leibniz,δ.leibniz_pow,u,smul_eq_mul]

lemma dq_rise (u : δ q=0) : δ (rise q a)=(q^2+q+1)*δ a := by
  simp [rise,δ.map_one_eq_zero,δ.leibniz,δ.leibniz_pow,u,smul_eq_mul]

def top (q a : K) := if q ≤ a then q^2+q+1 else (a+1)*(2*q+1)
def bot (q a : K) := if q ≤ a then q^2 else 2*a*q

lemma rate (h : 0 < q) (g : 0 < a) (f : δ (min q a)=0) :
    δ (rise q a)=top q a / bot q a * δ (a*q^2) := by
  by_cases l : q ≤ a
  · rw [min_eq_left l] at f
    rw [top,bot,ite_eq_left l,ite_eq_left l,dq_zero δ f,dq_rise δ f]
    field_simp
  rw [min_eq_right (le_of_not_ge l)] at f
  rw [top,bot,ite_eq_right l,ite_eq_right l,da_zero δ f,da_rise δ f]
  field_simp

lemma positive (h : 0 < q) (g : 0 < a) : 0 < top q a ∧ 0 < bot q a := by
  unfold top bot
  split <;> constructor <;> positivity

#print axioms rise_pos
#print axioms da_zero
#print axioms da_rise
#print axioms dq_zero
#print axioms dq_rise
#print axioms rate
#print axioms positive
end
end SigmaStretchMin

/-! The comparison strictly increases at every transition when the smaller prime is fixed. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (δ : Derivation ℚ K K) {q a x y : K}

lemma rise_index (h : 0 < q) (g : 1 < a) (f : δ (min q a)=0)
    (p : 0 < δ (a*q^2)) :
    0 < δ (rise q a) ∧ indexAt δ (a*q^2) < indexAt δ (rise q a) := by
  have u := zero_lt_one.trans g
  have r : 0 < δ (rise q a) := by
    rw [rate δ h u f]
    exact mul_pos (div_pos (positive h u).1 (positive h u).2) p
  have b := rise_pos h u
  refine ⟨r,?_⟩
  by_cases l : q ≤ a
  · rw [min_eq_left l] at f
    apply step_index δ (by positivity) p b r (l:=(q^2+q+1)/q^2) (c:=q*(q+1))
      (by positivity) (by positivity)
    · simp [δ.leibniz_div,δ.leibniz_pow,δ.map_one_eq_zero,f]
    · simp [δ.leibniz,δ.map_one_eq_zero,f]
    unfold mass
    rw [dq_rise δ f,dq_zero δ f]
    field_simp
    unfold rise
    ring
  rw [min_eq_right (le_of_not_ge l)] at f
  apply step_index δ (by positivity) p b r (l:=(a+1)/a) (c:=(3*a-1)/4)
    (by positivity) (by linarith)
  · simp [δ.leibniz_div,δ.map_one_eq_zero,f]
  · rw [show (3:K)=1+1+1 by norm_num,show (4:K)=1+1+1+1 by norm_num]
    simp only [δ.leibniz_div,δ.leibniz,map_add,map_sub,δ.map_one_eq_zero,f,smul_eq_mul]
    ring
  unfold mass
  rw [da_rise δ f,da_zero δ f]
  field_simp
  unfold rise
  ring

#print axioms rise_index
end
end SigmaStretchMin

/-! At a row with fixed cofactor the index records the logarithmic derivative of the derivative of the varying square base. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (δ : Derivation ℚ K K) {q a x y : K}

lemma moving (p : 0 < δ (a*q^2)) (f : δ a=0) : δ q≠0 := by
  rw [da_zero δ f] at p
  intro e
  rw [e,mul_zero] at p
  exact lt_irrefl _ p

lemma index_base (h : 0 < q) (g : 0 < a) (p : 0 < δ (a*q^2)) (f : δ a=0) :
    indexAt δ (a*q^2) = 2*δ (δ q)/δ q := by
  have m : mass δ (a*q^2)=4*a*(δ q)^2 := by
    rw [mass,da_zero δ f]
    field_simp
    ring
  have r : δ (4:K)=0 := by
    simpa using δ.map_natCast 4
  have j := moving δ p f
  rw [indexAt,m]
  simp only [δ.leibniz,δ.leibniz_pow,smul_eq_mul,f,r,nsmul_eq_mul]
  norm_num
  field_simp

lemma parallel {b : ℕ} (w : 2*x+1=(b:K)*y) (px : δ x≠0) (py : δ y≠0) :
    2*δ (δ x)/δ x=2*δ (δ y)/δ y := by
  have z : δ (2:K)=0 := by simpa using δ.map_natCast 2
  have k := congrArg δ w
  simp only [map_add,δ.leibniz,smul_eq_mul,z,δ.map_one_eq_zero,δ.map_natCast,mul_zero,
    add_zero] at k
  have e := congrArg δ k
  simp only [δ.leibniz,smul_eq_mul,z,δ.map_natCast,mul_zero,add_zero] at e
  rw [div_eq_div_iff px py]
  linear_combination δ y * e - δ (δ y) * k

lemma coupled {b : ℕ} (w : x+1=(b:K)*y) (p : δ x=0) (hb : 0 < b) :
    δ y=0 := by
  have g := congrArg δ w
  simp only [map_add,δ.leibniz,smul_eq_mul,p,δ.map_one_eq_zero,δ.map_natCast,mul_zero,
    add_zero] at g
  exact (mul_eq_zero.mp g.symm).resolve_left (by positivity)

#print axioms moving
#print axioms index_base
#print axioms parallel
#print axioms coupled
end
end SigmaStretchMin

/-! In a chain the logarithmic comparison separates the indices of any two varying square bases. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {k : ℕ} {q a : ℕ → K} {δ : Derivation ℚ K K}

def entry (q a : ℕ → K) (i : ℕ) := a i*q i^2

structure Track (δ : Derivation ℚ K K) (k : ℕ) (q a : ℕ → K) : Prop where
  start : δ (entry q a 0)=1
  qpos : ∀ i < k, 0 < q i
  apos : ∀ i < k, 1 < a i
  held : ∀ i < k, δ (min (q i) (a i))=0
  step : ∀ i < k, entry q a (i+1)=rise (q i) (a i)

namespace Track
variable (r : Track δ k q a)
include r

lemma grow (i : ℕ) (h : i ≤ k) : 0 < δ (entry q a i) := by
  induction i with
  | zero => rw [r.start]; exact zero_lt_one
  | succ i ih =>
    rw [r.step i h]
    exact (rise_index δ (r.qpos i h) (r.apos i h) (r.held i h) (ih (by omega))).1

lemma mono (i j : ℕ) (h : i < j) (v : j ≤ k) :
    indexAt δ (entry q a i) < indexAt δ (entry q a j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have t := (rise_index δ (r.qpos j v) (r.apos j v) (r.held j v) (r.grow j (by omega))).2
    rw [r.step j v]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · exact e.symm ▸ t
    exact lt_trans (ih e (by omega)) t

lemma free (i : ℕ) (h : i < k) (f : a i < q i) :
    δ (a i)=0 ∧ δ (q i) ≠ 0 ∧ indexAt δ (entry q a i)=2*δ (δ (q i))/δ (q i) := by
  have m := r.held i h
  rw [min_eq_right f.le] at m
  have p := r.grow i h.le
  exact ⟨m,moving (q:=q i) δ p m,index_base δ (r.qpos i h) (zero_lt_one.trans (r.apos i h)) p m⟩

lemma separate (i j : ℕ) (h : i < k) (v : j < k) (f : a i < q i) (g : a j < q j)
    (ne : i ≠ j) (b : ℕ) : 2*q i+1 ≠ (b:K)*q j := by
  intro e
  obtain ⟨_,x,p⟩ := r.free i h f
  obtain ⟨_,y,t⟩ := r.free j v g
  have u := p.trans ((parallel δ e x y).trans t.symm)
  rcases lt_or_gt_of_ne ne with l|l
  · exact (r.mono i j l v.le).ne u
  exact (r.mono j i l h.le).ne u.symm

lemma apart (i j : ℕ) (h : i < k) (v : j < k) (f : a i < q i) (g : a j < q j)
    (b : ℕ) (hb : 0 < b) : a i+1 ≠ (b:K)*q j :=
  fun e => (r.free j v g).2.1 (coupled δ e (r.free i h f).1 hb)
end Track

#print axioms Track.grow
#print axioms Track.mono
#print axioms Track.free
#print axioms Track.separate
#print axioms Track.apart
end
end SigmaStretchMin

/-! Product formula for the derivative with the smaller coordinates held fixed. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {k : ℕ} {q a : ℕ → K} {δ : Derivation ℚ K K}

namespace Track
variable (r : Track δ k q a)
include r

lemma product (j : ℕ) (hj : j ≤ k) :
    δ (entry q a j) = (∏ i ∈ range j, top (q i) (a i)) / ∏ i ∈ range j, bot (q i) (a i) := by
  induction j with
  | zero => simp [r.start]
  | succ j ih =>
    rw [r.step j hj,rate δ (r.qpos j hj) (zero_lt_one.trans (r.apos j hj)) (r.held j hj),
      prod_range_succ,prod_range_succ,← div_mul_div_comm,mul_comm,← ih (by omega)]
    rfl

end Track

#print axioms Track.product
end
end SigmaStretchMin

/-! The integer records, their size bounds and the two parts of the derivative ratio. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {k N B i j x y : ℕ} {q a : ℕ → ℕ}

def value (q a : ℕ → ℕ) (i : ℕ) := a i*q i^2

def num (r s : ℕ) := if r ≤ s then r^2+r+1 else (s+1)*(2*r+1)
def den (r s : ℕ) := if r ≤ s then r^2 else 2*s*r

def up (k : ℕ) (q a : ℕ → ℕ) := ∏ i ∈ range k, num (q i) (a i)
def down (k : ℕ) (q a : ℕ → ℕ) := ∏ i ∈ range k, den (q i) (a i)

structure Box (k N : ℕ) (q a : ℕ → ℕ) : Prop where
  scale : 256 ≤ N
  many : 200 ≤ k
  prime : ∀ i ≤ k, (q i).Prime ∧ (a i).Prime ∧ q i≠a i ∧ q i%3=2
  size : ∀ i ≤ k, N < q i ∧ N < a i ∧ value q a i ≤ N^5
  step : ∀ i < k, value q a (i+1)+1=(a i+1)*(q i^2+q i+1)

def Similar (B k : ℕ) (q a : ℕ → ℕ) :=
  ∀ i < k, ∀ j < k, a i < q i → a j < q j → q i ≤ B*q j

def Clean (k : ℕ) (q a : ℕ → ℕ) :=
  ∀ i < k, ∀ j < k, a i < q i → a j < q j →
    ¬q j ∣ a i+1 ∧ ¬q j ∣ 2*q i+1

lemma phi_coprime (p : y.Prime) (t : y%3=2) (x : ℕ) : y.Coprime (x^2+x+1) := by
  let _ : Fact (Nat.Prime y) := ⟨p⟩
  rw [p.coprime_iff_not_dvd]
  intro d
  have h := (ZMod.natCast_eq_zero_iff (x^2+x+1) y).mpr d
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
  have h3 : (x:ZMod y)^3=1 := by
    linear_combination ((x:ZMod y)-1)*h
  have nz : (x:ZMod y)≠0 := fun z => by simp [z] at h3
  have u := ZMod.pow_card_sub_one_eq_one nz
  have hy : y-1=3*(y/3)+1 := by omega
  rw [hy,pow_succ,pow_mul,h3,one_pow,one_mul] at u
  rw [u] at h
  have d3 : y∣3 := (ZMod.natCast_eq_zero_iff 3 y).mp (by norm_num at h ⊢; exact h)
  have := (Nat.prime_dvd_prime_iff_eq p Nat.prime_three).mp d3
  omega

namespace Box
variable (g : Box k N q a)
include g

lemma big : 0 < N := lt_of_lt_of_le (by decide) g.scale

lemma vp (l : i ≤ k) : 0 < value q a i :=
  mul_pos (g.prime i l).2.1.pos (pow_pos (g.prime i l).1.pos _)

lemma positive : 0 < up k q a ∧ 0 < down k q a := by
  constructor
  · apply prod_pos
    intro i _
    unfold num
    split <;> positivity
  apply prod_pos
  intro i h
  have p := g.prime i (mem_range.mp h).le
  have := p.1.pos
  have := p.2.1.pos
  unfold den
  split <;> positivity

lemma bounded (l : i ≤ k) : min (q i) (a i) ≤ N^5 :=
  (min_le_right _ _).trans ((Nat.le_mul_of_pos_right _ (pow_pos (g.prime i l).1.pos 2)).trans
    (g.size i l).2.2)

end Box

#print axioms phi_coprime
#print axioms Box.big
#print axioms Box.vp
#print axioms Box.positive
#print axioms Box.bounded
end
end SigmaStretchMin

/-! Base primes at the rows with smaller cofactor survive cancellation. The other base primes contribute their squares. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {k N B i j x y : ℕ} {q a : ℕ → ℕ}

def smallQ (k : ℕ) (q a : ℕ → ℕ) := (range k).filter fun i => q i ≤ a i
def largeQ (k : ℕ) (q a : ℕ → ℕ) := (range k).filter fun i => ¬q i ≤ a i
def tailNum (k : ℕ) (q a : ℕ → ℕ) := ∏ i ∈ largeQ k q a, (a i+1)*(2*q i+1)

lemma split_den (k : ℕ) (q a : ℕ → ℕ) :
    down k q a = (∏ i ∈ smallQ k q a, q i^2) * ∏ i ∈ largeQ k q a, 2*a i*q i := by
  unfold down den smallQ largeQ
  rw [prod_ite]

lemma split_num (k : ℕ) (q a : ℕ → ℕ) :
    up k q a = (∏ i ∈ smallQ k q a, (q i^2+q i+1)) * tailNum k q a := by
  unfold up num smallQ tailNum largeQ
  rw [prod_ite]

namespace Box
variable (g : Box k N q a)
include g

lemma survives (clean : Clean k q a) :
    (∏ i ∈ largeQ k q a, q i).Coprime (up k q a) := by
  apply Nat.Coprime.prod_left
  intro j v
  obtain ⟨l,h⟩ := mem_filter.mp v
  have t := mem_range.mp l
  obtain ⟨pj,_,_,r⟩ := g.prime j t.le
  apply Nat.Coprime.prod_right
  intro i p
  unfold num
  split
  · exact phi_coprime pj r _
  rename_i u
  obtain ⟨e,f⟩ := clean i (mem_range.mp p) j t (lt_of_not_ge u) (lt_of_not_ge h)
  exact Nat.Coprime.mul_right (pj.coprime_iff_not_dvd.mpr e) (pj.coprime_iff_not_dvd.mpr f)

lemma small_part :
    (∏ i ∈ smallQ k q a, q i^2).Coprime (∏ i ∈ smallQ k q a, (q i^2+q i+1)) := by
  apply Nat.Coprime.prod_left
  intro j v
  obtain ⟨pj,_,_,r⟩ := g.prime j (mem_range.mp (mem_filter.mp v).1).le
  exact Nat.Coprime.prod_right fun i _ => (phi_coprime pj r (q i)).pow_left 2

lemma saving_low {s : Finset ℕ} (w : s ⊆ range k) (d : ℕ) :
    N^(d*s.card) ≤ ∏ i ∈ s, q i^d := by
  rw [pow_mul,← prod_const]
  exact prod_le_prod fun i hi => Nat.pow_le_pow_left (g.size i (mem_range.mp (w hi)).le).1.le d

end Box

#print axioms split_den
#print axioms split_num
#print axioms Box.survives
#print axioms Box.small_part
#print axioms Box.saving_low
end
end SigmaStretchMin

/-! The surviving denominator of the derivative is large in either distribution of the two row types. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {k N B i j x y : ℕ} {q a : ℕ → ℕ}

namespace Box
variable (g : Box k N q a)
include g

lemma price :
    tailNum k q a ≤ N^(6*(largeQ k q a).card) := by
  rw [pow_mul,← prod_const]
  apply prod_le_prod
  intro i u
  have l := (mem_range.mp (mem_filter.mp u).1).le
  have p := (g.prime i l).1.pos
  have r := (g.prime i l).2.1.pos
  have m : (a i+1)*(2*q i+1) ≤ (2*a i)*(3*q i) :=
    Nat.mul_le_mul (by omega) (by omega)
  have v : a i*q i ≤ N^5 := by
    exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2≠0) _)).trans (g.size _ l).2.2
  apply m.trans
  rw [show (2*a i)*(3*q i)=6*(a i*q i) by ring,show N^6=N*N^5 by ring]
  exact Nat.mul_le_mul (le_trans (by decide) g.scale) v

omit g in
lemma large_part_dvd : (∏ i ∈ largeQ k q a, q i) ∣ down k q a := by
  rw [split_den]
  apply dvd_mul_of_dvd_right
  exact prod_dvd_prod_of_dvd _ _ fun i _ => dvd_mul_left _ _

lemma keep_large (clean : Clean k q a) (w : down k q a ∣ up k q a*(value q a 0*y))
    (p : 0 < y) : N^(largeQ k q a).card ≤ N^5*y := by
  have d := (g.survives clean).dvd_of_dvd_mul_left (dvd_trans large_part_dvd w)
  have h := g.saving_low (s:=largeQ k q a) (filter_subset _ _) 1
  simp only [one_mul,pow_one] at h
  exact h.trans ((Nat.le_of_dvd (mul_pos (g.vp (Nat.zero_le _)) p) d).trans
    (Nat.mul_le_mul_right _ (g.size 0 (Nat.zero_le _)).2.2))

lemma keep_small (w : down k q a ∣ up k q a*(value q a 0*y)) (p : 0 < y) :
    N^(2*(smallQ k q a).card) ≤ N^(6*(largeQ k q a).card+5)*y := by
  rw [split_den,split_num,mul_assoc] at w
  have d := g.small_part.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_right _ _) w)
  have h := g.saving_low (s:=smallQ k q a) (filter_subset _ _) 2
  have t : 0 < tailNum k q a := prod_pos (fun _ _ => by positivity)
  refine h.trans ((Nat.le_of_dvd (mul_pos t (mul_pos (g.vp (Nat.zero_le _)) p)) d).trans ?_)
  rw [pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul g.price (g.size 0 (Nat.zero_le _)).2.2)

end Box

#print axioms Box.price
#print axioms Box.large_part_dvd
#print axioms Box.keep_large
#print axioms Box.keep_small
end
end SigmaStretchMin

/-! A denominator of size at least the thirty-fifth power of the scale after including the starting value in the numerator. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {k N B i j x y : ℕ} {q a : ℕ → ℕ}

lemma lower_power (p : 0 < N) {u v : ℕ} (t : u+35 ≤ v)
    (e : N^v ≤ N^u*y) : N^35 ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos p u)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right p t).trans e

namespace Box
variable (g : Box k N q a)
include g

theorem large_den (clean : Clean k q a) (p : 0 < y)
    (w : down k q a ∣ up k q a*(value q a 0*y)) : N^35 ≤ y := by
  by_cases h : 40 ≤ (largeQ k q a).card
  · exact lower_power g.big h (g.keep_large clean w p)
  have c : (smallQ k q a).card+(largeQ k q a).card=k := by
    unfold smallQ largeQ
    rw [card_filter_add_card_filter_not, card_range]
  have := g.many
  exact lower_power g.big (by omega) (g.keep_small w p)

end Box

def reduced (k : ℕ) (q a : ℕ → ℕ) :=
  down k q a / Nat.gcd (up k q a * value q a 0) (down k q a)

def other (k : ℕ) (q a : ℕ → ℕ) :=
  up k q a * value q a 0 / Nat.gcd (up k q a * value q a 0) (down k q a)

lemma ratio {s d t : ℕ} (p : 0 < s) (b : 0 < d) (l : 0 < t) :
    0 < s/s.gcd d ∧ 0 < d/s.gcd d ∧ (d/s.gcd d).Coprime (s/s.gcd d) ∧
    d ∣ s*(d/s.gcd d) ∧
    (s:ℚ)/(d*t)=((s/s.gcd d:ℕ):ℚ)/(((d/s.gcd d:ℕ):ℚ)*t) := by
  have h := Nat.gcd_pos_of_pos_left d p
  have f := Nat.div_mul_cancel (Nat.gcd_dvd_left s d)
  have g := Nat.div_mul_cancel (Nat.gcd_dvd_right s d)
  have u : 0 < s/s.gcd d := Nat.div_pos (Nat.le_of_dvd p (Nat.gcd_dvd_left s d)) h
  have w : 0 < d/s.gcd d := Nat.div_pos (Nat.le_of_dvd b (Nat.gcd_dvd_right s d)) h
  refine ⟨u,w,(Nat.coprime_div_gcd_div_gcd h).symm,?_,?_⟩
  · refine ⟨s/s.gcd d,?_⟩
    calc
      _ = s/s.gcd d*s.gcd d*(d/s.gcd d) := by rw [f]
      _ = d*(s/s.gcd d) := by rw [mul_assoc,mul_comm (s.gcd d),g,mul_comm]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (show s*(d/s.gcd d*t) = s/s.gcd d*(d*t) from calc
    _ = s/s.gcd d*s.gcd d*(d/s.gcd d*t) := by rw [f]
    _ = _ := by rw [mul_assoc,← mul_assoc (s.gcd d),mul_comm (s.gcd d),g])

#print axioms lower_power
#print axioms Box.large_den
#print axioms ratio
end
end SigmaStretchMin

/-! After the cost of the initial and final states, at least thirty-five powers are available before accounting for support. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {k N B i j x y : ℕ} {q a : ℕ → ℕ}

def jacs (k : ℕ) (q a : ℕ → ℕ) : Bool → ℚ
  | false => 1/(value q a 0:ℚ)
  | true => ((up k q a:ℚ)/down k q a)/value q a k

theorem Box.cost (g : Box k N q a) (clean : Clean k q a) :
    let w := reduced k q a
    let r := other k q a
    0 < r ∧ 0 < w ∧ N^35 ≤ w ∧ w.Coprime r ∧
      jacs k q a true=jacs k q a false*((r:ℚ)/(w*value q a k)) := by
  have u := g.vp (i:=0) (Nat.zero_le k)
  have t := g.vp (i:=k) le_rfl
  obtain ⟨v,b⟩ := g.positive
  obtain ⟨h,p,c,e,s⟩ := ratio (mul_pos v u) b t
  rw [mul_assoc] at e
  refine ⟨h,p,g.large_den clean p e,c,?_⟩
  change ((up k q a:ℚ)/down k q a)/value q a k =
    1/(value q a 0:ℚ)*(((other k q a):ℚ)/((reduced k q a:ℚ)*value q a k))
  rw [other,reduced,← s,Nat.cast_mul]
  field_simp

#print axioms Box.cost
end
end SigmaStretchMin

/-! Control both logarithmic charts at each prime by the same product of entries. The denominator of the relative slope can be coprime to the entire product. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

lemma both (F : Bool → I → ℚ) (J : Bool → ℚ) (jn : J false≠0)
    (jr : J true=J false*((x:ℚ)/y))
    (dv : w ∣ y) (co : w.Coprime x) (xp : 0< x) (yp : 0< y)
    (base : ∀ l, ∀ v : FinPlace ℚ, v.abv (d:ℚ)=1 → ∀ j, v.abv (F l j)=1)
    (v : Place ℚ) :
    ∃ k, benefit w d (J false) v ≤ log (v.abv (J k))-penalty v (F k) := by
  cases v with
  | inf v =>
    refine ⟨false,?_⟩
    unfold benefit
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) w,inf_log,Int.cast_natCast,sub_self,zero_add]
    exact sub_le_sub_left (le_trans (penalty_le ..) (fee_nn ..)) _
  | fin v =>
    unfold benefit
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      zero_sub,←Int.cast_natCast (R:=ℚ) w,Place.abv_fin]
    change ∃ k, ord v w+log (v.abv (J false))-fee (d:ℚ) v.place ≤
      log (v.abv (J k))-penalty v.place (F k)
    by_cases pos : 0< ord v w
    · refine ⟨true,?_⟩
      have z := mark_order v co dv yp xp pos
      have a : v.abv (J false)≠0 := (v.abv.pos jn).ne'
      have b : v.abv ((x:ℚ)/y)≠0 := (v.abv.pos (by positivity : (x:ℚ)/y≠0)).ne'
      rw [jr,map_mul,Real.log_mul a b]
      apply sub_le_sub _ (baseline v _ (base true v))
      rw [add_comm]
      exact add_le_add_right z _
    exact ⟨false,sub_le_sub (add_le_of_nonpos_left (le_of_not_gt pos)) (baseline v _ (base false v))⟩

#print axioms both
end
end SigmaStretchMin

/-! The charge is bounded by the two endpoint states and at most four selected smaller primes. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

def tickets (k : ℕ) (q a : ℕ → ℕ) (e : I → Fin k) (j : I) := min (q (e j)) (a (e j))

def paid [Fintype I] (k : ℕ) (q a : ℕ → ℕ) (e : I → Fin k) :=
  value q a 0*(value q a k * ∏ i, tickets k q a e i)

def records (k : ℕ) (q a : ℕ → ℕ) (e : I → Fin k) :=
  marks (value q a 0) (value q a k) (tickets k q a e) id

namespace Box
variable (g : Box k m q a) (e : I → Fin k)
include g

lemma enough (i : I) : 0 < tickets k q a e i :=
  lt_min (g.prime _ (e i).isLt.le).1.pos (g.prime _ (e i).isLt.le).2.1.pos

lemma defined (b : Bool) (l : Option I) : records k q a e b l ≠ 0 := by
  have p := g.vp (i:=0) (Nat.zero_le k)
  have t := g.vp (i:=k) le_rfl
  cases l with
  | none => cases b <;> simp only [records,marks,chart,Option.elim_none,side] <;> positivity
  | some i => change (tickets k q a e i:ℚ)≠0; exact_mod_cast (g.enough e i).ne'

variable [Fintype I]

lemma paid_pos : 0 < paid k q a e :=
  mul_pos (g.vp (Nat.zero_le k)) (mul_pos (g.vp le_rfl) (prod_pos (fun i _ => g.enough e i)))

lemma paid_bound (c : Fintype.card I ≤ 4) : paid k q a e ≤ m^30 := by
  have t : ∏ i, tickets k q a e i ≤ m^(5*Fintype.card I) := by
    rw [pow_mul,←card_univ,←prod_const]
    exact prod_le_prod fun i _ => g.bounded (e i).isLt.le
  refine (Nat.mul_le_mul (g.size 0 (Nat.zero_le k)).2.2
    (Nat.mul_le_mul (g.size k le_rfl).2.2 t)).trans ?_
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right g.big (by omega)

omit g in
lemma unit_cost (b : Bool) (v : FinPlace ℚ) (h : v.abv (paid k q a e:ℚ)=1)
    (i : Option I) : v.abv (records k q a e b i)=1 := by
  cases i with
  | none =>
    cases b
    · exact unit_dvd v (dvd_mul_right (value q a 0) _) h
    exact unit_dvd v (dvd_mul_of_dvd_right (dvd_mul_right (value q a k) _) _) h
  | some j =>
    have p : tickets k q a e j ∣ ∏ i, tickets k q a e i := dvd_prod_of_mem _ (mem_univ j)
    exact unit_dvd v (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right p _) _) h

end Box

#print axioms Box.enough
#print axioms Box.defined
#print axioms Box.paid_pos
#print axioms Box.paid_bound
#print axioms Box.unit_cost
end
end SigmaStretchMin

/-! In any clean box these two charts gain at least five times the logarithm of the scale. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

variable [Fintype I]

def award (k : ℕ) (q a : ℕ → ℕ) (e : I → Fin k) :=
  log (reduced k q a:ℝ) - log (rad (paid k q a e):ℝ)

namespace Box
variable (g : Box k m q a)
include g

lemma gains (c : Clean k q a) (e : I → Fin k) (n : Fintype.card I ≤ 4) :
    5*log (m:ℝ) ≤ award k q a e := by
  have h : rad (paid k q a e) ≤ m^30 :=
    (Nat.le_of_dvd (g.paid_pos e) (show rad (paid k q a e)∣paid k q a e from
      UniqueFactorizationMonoid.radical_dvd_self)).trans (g.paid_bound e n)
  have p := log_le_nat (pow_pos g.big 35) (g.cost c).2.2.1
  have r := log_le_nat (show 0 < rad (paid k q a e) from Nat.radical_pos _) h
  rw [Nat.cast_pow, Real.log_pow] at p r
  unfold award
  push_cast at p r ⊢
  linarith

lemma lower (c : Clean k q a) (e : I → Fin k) (L : ℝ)
    (h : ∀ sel : Place ℚ → Bool, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (jacs k q a (sel v))) - penalty v (records k q a e (sel v))) ≤ L) :
    award k q a e ≤ L := by
  apply benefit_bound (records k q a e) (jacs k q a) (g.defined e) (g.paid_pos e) _ L h
  intro v
  obtain ⟨x,y,_,z,j⟩ := g.cost c
  have p := g.vp (i:=0) (Nat.zero_le k)
  have w := g.vp (i:=k) le_rfl
  apply both _ _ (x:=other k q a) (y:=reduced k q a*value q a k) ?_ ?_
    (dvd_mul_right _ _) z x (mul_pos y w) (unit_cost e) v
  · rw [jacs]
    positivity
  rwa [Nat.cast_mul]

end Box

#print axioms Box.gains
#print axioms Box.lower
end
end SigmaStretchMin

/-! The relative Jacobian inequality forbids a clean sequence on which the two specified Jacobians and their coordinate systems are realized. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

lemma Box.jn (h : Box k i (s j) (t j)) (l : Bool) : jacs k (s j) (t j) l≠0 := by
  have p := h.vp (i:=0) (Nat.zero_le k)
  have r := h.vp (i:=k) le_rfl
  obtain ⟨v,w⟩ := h.positive
  cases l <;> rw [jacs] <;> positivity

variable [Fintype I] [DecidableEq I] [Algebra.EssFiniteType ℚ K]

theorem budget (h : ∀ n, Box k (m n) (s n) (t n))
    (hv : ∀ n, H n ≤ 5*log (m n:ℝ)) (modl : Model H φ)
    (clean : ∀ᶠ n in u, Clean k (s n) (t n))
    (e : I → Fin k) (c : Fintype.card I ≤ 4) (b : Basis (Option I) K Ω[K⁄ℚ])
    (f : Bool → Option I → K) (J : Bool → K)
    (jac : ∀ l, J l=b.det (fun j => dlog ℚ (f l j)))
    (ef : ∀ l r, φ (f l r)=liftQ u (fun n => records k (s n) (t n) e l r))
    (ej : ∀ l, φ (J l)=liftQ u (fun n => jacs k (s n) (t n) l)) : False := by
  have hf (l r) : f l r≠0 := SigmaRank.nonzero (ef l r) (fun n => (h n).defined e l r)
  have hj (l) : J l≠0 := SigmaRank.nonzero (ej l) (fun n => (h n).jn l)
  have ht := fun z => mem_bddHeight.mp (modl.ht z)
  have hd : ∃ r, ∀ _ : ℕ, finrank ℚ ℚ ≤ r := ⟨_,fun _ => le_rfl⟩
  have h1 := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd modl.lim (cheap_Q modl.lim) ht b f hf J jac hj
    (by norm_num : (0:ℝ)<1/4)
  have h2 : ∀ᶠ n in u, ∀ l, jacs k (s n) (t n) l=(φ (J l)).rep n :=
    eventually_all.mpr fun l => mk_eq_iff.mp (ej l).symm
  have h3 : ∀ᶠ n in u, ∀ l r, records k (s n) (t n) e l r=(φ (f l r)).rep n :=
    eventually_all.mpr fun l => eventually_all.mpr fun r => mk_eq_iff.mp (ef l r).symm
  have h4 := (Tiny.const modl.lim (charge ℚ ℚ)) (1/4) (by norm_num)
  obtain ⟨n,⟨w,⟨r,z⟩,a'⟩,p⟩ := ((h1.and ((h2.and h3).and clean)).and
    (h4.and (modl.lim.eventually (eventually_gt_atTop 0)))).exists
  have bound := (h n).lower a' e (charge ℚ ℚ+1/4*H n) (fun sel => by
    simpa only [←r,←z] using w sel)
  linarith [(h n).gains a' e c,hv n,p.1,p.2]

#print axioms Box.jn
#print axioms budget
end
end SigmaStretchMin

/-! Transport the order of rational representatives to the field of the model. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

def Faithful (φ : K →+* U u) := ∀ x y : K, ∀ X Y : ℕ → ℕ,
  φ x=N u X → φ y=N u Y → (x < y ↔ ∀ᶠ n in u, X n < Y n)

lemma order_field {E : Type} [Field E] (f : E →+* U u) :
    ∃ (_ : LinearOrder E) (_ : IsStrictOrderedRing E), Faithful f := by
  let g := (germEquiv u ℚ).toRingHom.comp f
  let _ : LinearOrder E := LinearOrder.lift' g g.injective
  let _ : IsStrictOrderedRing E := Function.Injective.isStrictOrderedRing g (map_zero _)
    (map_one _) (map_add _) (map_mul _) (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)
  refine ⟨inferInstance,inferInstance,?_⟩
  intro x y X Y a b
  change (germEquiv u ℚ (f x) < germEquiv u ℚ (f y)) ↔ _
  rw [a,b,N,N,liftQ,germEquiv_mk,germEquiv_mk,Germ.coe_lt]
  simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma natural (u : Ultrafilter ℕ) (φ : K →+* U u) (j : ℕ) :
    φ (j:K)=N u (fun _ => j) := by
  rw [map_natCast,N]
  exact (map_natCast (liftQ u) j).symm

variable (v : Faithful φ)
include v

omit [IsStrictOrderedRing K] in
lemma read_gt {x : K} {X : ℕ → ℕ} (e : φ x=N u X)
    (h : ∀ n, 1 < X n) : 1 < x := by
  have a := natural u φ 1
  rw [Nat.cast_one] at a
  exact (v _ _ _ _ a e).mpr (.of_forall h)

omit [IsStrictOrderedRing K] in
lemma read_min {x y : K} {X Y : ℕ → ℕ} (a : φ x=N u X) (b : φ y=N u Y) :
    φ (min x y)=N u (fun n => min (X n) (Y n)) := by
  rcases lt_or_ge x y with h|h
  · rw [min_eq_left h.le,a]
    apply mk_eq_mk.mpr
    exact ((v _ _ _ _ a b).mp h).mono fun n p => by simp only [min_eq_left p.le]
  rw [min_eq_right h,b]
  have r : ∀ᶠ n in u, Y n ≤ X n := by
    rw [←not_lt] at h
    rw [v _ _ _ _ a b,not_eventually,Ultrafilter.frequently_iff_eventually] at h
    simpa using h
  apply mk_eq_mk.mpr
  exact r.mono fun n p => by simp only [min_eq_right p]

#print axioms order_field
#print axioms natural
#print axioms read_gt
#print axioms read_min
end
end SigmaStretchMin

/-! A bounded quotient witnessing divisibility would supply an exact affine relation over the ultrafield. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

lemma affine_avoid {x y : K} {X Y : ℕ → ℕ} (e : φ x=N u X) (l : φ y=N u Y)
    (b r : ℕ) (f : ∀ m : ℕ, r*x+1≠m*y) :
    ∀ᶠ n in u, ∀ m : Fin b, r*X n+1≠m.val*Y n := by
  apply eventually_all.mpr
  intro c
  have h : N u (fun n => r*X n+1) ≠ N u (fun n => c.val*Y n) := by
    have t := mt (φ.injective (a₁:=r*x+1) (a₂:=(c.val:K)*y)) (f c.val)
    rw [map_add,map_mul,map_mul,e,l,natural u φ r,natural u φ c.val,map_one] at t
    simp only [N,Nat.cast_add,Nat.cast_mul,Nat.cast_one,← map_mul,← map_add,← map_one (liftQ u)]
      at t ⊢
    exact t
  have g := mk_ne_mk.mp h
  exact g.mono fun i a eq => a (congrArg (fun n : ℕ => (n:ℚ)) eq)

lemma bounded_div {x y r : ℕ} (p : 0 < y) (h : x ≤ B*y)
    (f : ∀ m : Fin (r*B+2), r*x+1 ≠ m.val*y) : ¬ y ∣ r*x+1 := by
  rintro ⟨z,e⟩
  have v : z ≤ r*B+1 := by
    apply Nat.le_of_mul_le_mul_right _ p
    rw [mul_comm z,← e,add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left r h) p
  exact f ⟨z,by omega⟩ (e.trans (mul_comm _ _))

lemma not_two_self {p : ℕ} (l : p.Prime) : ¬p ∣ 2*p+1 := by
  intro h
  have t := (Nat.dvd_add_right (dvd_mul_left p 2)).mp h
  exact l.not_dvd_one t

#print axioms affine_avoid
#print axioms bounded_div
#print axioms not_two_self
end
end SigmaStretchMin

/-! A field model of a sequence of chains. The terminal state only needs to represent its value. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

structure Sample (φ : K →+* U u) (k : ℕ) (m : ℕ → ℕ) (s t : ℕ → ℕ → ℕ)
    (q a : ℕ → K) : Prop where
  obs : Faithful φ
  box : ∀ n, Box k (m n) (s n) (t n)
  base : ∀ i < k, φ (q i)=N u (fun n => s n i)
  coeff : ∀ i < k, φ (a i)=N u (fun n => t n i)
  term : ∀ i ≤ k, φ (entry q a i)=N u (fun n => value (s n) (t n) i)

def smalls (k : ℕ) (q a : ℕ → K) (i : Fin k) := min (q i) (a i)

namespace Sample
variable (g : Sample φ k m s t q a)
include g
omit [IsStrictOrderedRing K] in
lemma choice (i : Fin k) :
    φ (smalls k q a i)=N u (fun n => min (s n i) (t n i)) :=
  read_min g.obs (g.base _ i.isLt) (g.coeff _ i.isLt)

omit [IsStrictOrderedRing K] in
lemma primary (w : i < k) : 1 < q i :=
  read_gt g.obs (g.base i w) (fun n => ((g.box n).prime i w.le).1.one_lt)

omit [IsStrictOrderedRing K] in
lemma secondary (w : i < k) : 1 < a i :=
  read_gt g.obs (g.coeff i w) (fun n => ((g.box n).prime i w.le).2.1.one_lt)

lemma eqn (w : i < k) : entry q a (i+1) = rise (q i) (a i) := by
  rw [rise,eq_sub_iff_add_eq]
  apply φ.injective
  rw [map_add,map_mul,map_add,map_add,map_add,map_pow,map_one,g.term (i+1) w,g.base i w,g.coeff i w]
  simp only [N,← map_one (liftQ u),← map_pow,← map_add,← map_mul]
  apply congrArg (liftQ u)
  funext n
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply]
  exact_mod_cast (g.box n).step i w

lemma to_track (δ : Derivation ℚ K K) (p : δ (entry q a 0)=1)
    (f : ∀ j : Fin k, δ (smalls k q a j)=0) : Track δ k q a :=
  ⟨p,fun _ h => zero_lt_one.trans (g.primary h),fun _ h => g.secondary h,
    fun i h => f ⟨i,h⟩,fun _ h => g.eqn h⟩

end Sample

#print axioms Sample.choice
#print axioms Sample.primary
#print axioms Sample.secondary
#print axioms Sample.eqn
#print axioms Sample.to_track
end
end SigmaStretchMin

/-! For comparable varying bases, a cancelled prime would give a bounded quotient. Strict increase rules out every such quotient. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}
variable {δ : Derivation ℚ K K}

namespace Sample
variable (g : Sample φ k m s t q a) (r : Track δ k q a)
    (sim : ∀ n, Similar B k (s n) (t n))
include g r sim

lemma pair (i j : Fin k) :
    ∀ᶠ n in u, t n i < s n i → t n j < s n j →
      ¬s n j ∣ t n i+1 ∧ ¬s n j ∣ 2*s n i+1 := by
  by_cases e : ∀ᶠ n in u, t n i < s n i
  · by_cases f : ∀ᶠ n in u, t n j < s n j
    · have x := (g.obs _ _ _ _ (g.coeff _ i.isLt) (g.base _ i.isLt)).mpr e
      have y := (g.obs _ _ _ _ (g.coeff _ j.isLt) (g.base _ j.isLt)).mpr f
      have p := affine_avoid (g.coeff _ i.isLt) (g.base _ j.isLt) (1*B+2) 1 (by
        intro b
        rw [Nat.cast_one,one_mul]
        rcases b.eq_zero_or_pos with h|h
        · have := g.secondary i.isLt
          rw [h,Nat.cast_zero,zero_mul]
          linarith
        exact r.apart _ _ i.isLt j.isLt x y b h)
      have v : ∀ᶠ n in u, t n i < s n i → t n j < s n j → ¬s n j ∣ 2*s n i+1 := by
        by_cases l : i.val=j.val
        · have h : i=j := Fin.ext l
          subst j
          exact .of_forall fun n _ _ => not_two_self ((g.box n).prime _ i.isLt.le).1
        have h := affine_avoid (g.base _ i.isLt) (g.base _ j.isLt) (2*B+2) 2 (by
          intro b
          rw [Nat.cast_ofNat]
          exact r.separate _ _ i.isLt j.isLt x y l b)
        filter_upwards [h] with n z a' b'
        exact bounded_div ((g.box n).prime _ j.isLt.le).1.pos (sim n _ i.isLt _ j.isLt a' b') z
      filter_upwards [p,v] with n z vv a' b'
      refine ⟨?_,vv a' b'⟩
      have h := bounded_div ((g.box n).prime _ j.isLt.le).1.pos
        (a'.le.trans (sim n _ i.isLt _ j.isLt a' b')) z
      simpa only [one_mul] using h
    rw [not_eventually,Ultrafilter.frequently_iff_eventually] at f
    exact f.mono fun _ z _ d => (z d).elim
  rw [not_eventually,Ultrafilter.frequently_iff_eventually] at e
  exact e.mono fun _ z d => (z d).elim

theorem clean : ∀ᶠ n in u, Clean k (s n) (t n) := by
  have h := eventually_all.mpr fun i => eventually_all.mpr fun j => g.pair r sim i j
  exact h.mono fun _ v i hi j hj => v ⟨i,hi⟩ ⟨j,hj⟩

end Sample

#print axioms Sample.pair
#print axioms Sample.clean
end
end SigmaStretchMin

/-! Transfer the numerator and denominator of a single derivative to rational representatives. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}
variable {δ : Derivation ℚ K K}

namespace Sample
variable (g : Sample φ k m s t q a)
include g

lemma factors (w : i < k) :
    φ (top (q i) (a i))=N u (fun n => num (s n i) (t n i)) ∧
    φ (bot (q i) (a i))=N u (fun n => den (s n i) (t n i)) := by
  have e := g.base i w
  have f := g.coeff i w
  have l := g.obs _ _ _ _ f e
  by_cases b : q i ≤ a i
  · have v : ∀ᶠ n in u, s n i ≤ t n i := by
      rw [←not_lt,l,not_eventually,Ultrafilter.frequently_iff_eventually] at b
      simpa using b
    rw [top,bot,ite_eq_left b,ite_eq_left b,map_add,map_add,map_pow,e,map_one]
    simp only [N,← map_one (liftQ u),← map_pow,← map_add]
    constructor <;> apply mk_eq_mk.mpr
    · filter_upwards [v] with n h
      simp [num,h]
    filter_upwards [v] with n h
    simp [den,h]
  have v := l.mp (lt_of_not_ge b)
  rw [top,bot,ite_eq_right b,ite_eq_right b,map_mul,map_mul,map_mul,map_add,map_add,map_mul,e,f,
    map_one,map_ofNat]
  simp only [N,← map_one (liftQ u),← map_ofNat (liftQ u),← map_mul,← map_add]
  constructor <;> apply mk_eq_mk.mpr
  · filter_upwards [v] with n h
    simp [num,not_le.mpr h]
  filter_upwards [v] with n h
  simp [den,not_le.mpr h]

end Sample

#print axioms Sample.factors
end
end SigmaStretchMin

/-! Represent the two coordinate lists and both determinants by the ordinary integer data. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}
variable {δ : Derivation ℚ K K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma prod_eval {f : ℕ → K} {v : ℕ → ℕ → ℕ}
    (r : ∀ i < k, φ (f i)=N u (fun n => v n i)) :
    φ (∏ i ∈ range k, f i)=N u (fun n => ∏ i ∈ range k, v n i) := by
  rw [map_prod]
  have e : (fun n => ((∏ i ∈ range k, v n i:ℕ):ℚ)) =
      ∏ i ∈ range k, (fun n => (v n i:ℚ)) := by
    funext n
    rw [prod_apply,Nat.cast_prod]
  rw [N,e,map_prod]
  exact prod_congr rfl fun i h => r i (mem_range.mp h)

namespace Sample
variable (g : Sample φ k m s t q a)
include g

omit [IsStrictOrderedRing K] in
lemma coords (e : I → Fin k) (l : Bool) (j : Option I) :
    φ (chart (smalls k q a) e (side (entry q a 0) (entry q a k) l) j) =
    liftQ u (fun n => records k (s n) (t n) e l j) := by
  cases j with
  | some i => exact g.choice (e i)
  | none =>
    cases l
    · exact g.term 0 (Nat.zero_le k)
    exact g.term k le_rfl

lemma change (r : Track δ k q a) :
    φ (δ (entry q a k))=N u (fun n => up k (s n) (t n))/N u (fun n => down k (s n) (t n)) := by
  rw [r.product k le_rfl,map_div₀]
  exact congrArg₂ (· / ·)
    (prod_eval (v:=fun n i => num (s n i) (t n i)) (fun _ h => (g.factors h).1))
    (prod_eval (v:=fun n i => den (s n i) (t n i)) (fun _ h => (g.factors h).2))

lemma dets (r : Track δ k q a) (l : Bool) :
    φ (side (1/entry q a 0) (δ (entry q a k)/entry q a k) l) =
      liftQ u (fun n => jacs k (s n) (t n) l) := by
  cases l
  · rw [side,map_div₀,map_one,g.term 0 (Nat.zero_le k),N,liftQ,← map_one (liftQ u),← mk_div]
    rfl
  rw [side,map_div₀,g.change r,g.term k le_rfl,N,N,N,liftQ,←mk_div,←mk_div]
  rfl

end Sample

#print axioms prod_eval
#print axioms Sample.coords
#print axioms Sample.change
#print axioms Sample.dets
end
end SigmaStretchMin

/-! In a model of rank at most five there is no such differential basis. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

theorem Sample.exclude (g : Sample φ k m s t q a) (sim : ∀ n, Similar B k (s n) (t n))
    (hv : ∀ n, H n ≤ 5*log (m n:ℝ)) (modl : Model H φ) [Algebra.EssFiniteType ℚ K]
    (dim : finrank K Ω[K⁄ℚ] ≤ 5) [Fintype I] [DecidableEq I] (e : I → Fin k)
    (b : Basis (Option I) K Ω[K⁄ℚ]) (v : Frame (entry q a 0) (smalls k q a) e b) : False := by
  rw [Module.finrank_eq_card_basis b,Fintype.card_option] at dim
  let δ := (column b).compDer (D ℚ K)
  have r := g.to_track δ v.dy v.dc
  refine budget g.box hv modl (g.clean r sim) e (by omega) b
    (fun l => chart (smalls k q a) e (side (entry q a 0) (entry q a k) l))
    (side (1/entry q a 0) (δ (entry q a k)/entry q a k)) ?_ (g.coords e) (g.dets r)
  intro l
  rw [v.jac]
  cases l
  · simp only [side,v.dy]
  rfl

#print axioms Sample.exclude
end
end SigmaStretchMin

/-! The logarithmic frame construction only needs a spanning set of differentials. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [CharZero K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

open Set in
theorem basis_of_span {A : Type} [Finite A] (y : K) (a : A → K)
    (h : D ℚ K y ∉ dSpan ℚ (range a)) (full : dSpan ℚ (insert y (range a))=⊤) :
    ∃ (I : Type) (_ : Fintype I) (m : I → A) (b : Basis (Option I) K Ω[K⁄ℚ]), Frame y a m b := by
  classical
  obtain ⟨J,m,inj,he,li⟩ := exists_linearIndependent' K (dlog ℚ ∘ a)
  let _ : Finite J := Finite.of_injective m inj
  have hspan : Submodule.span K (range ((dlog ℚ ∘ a) ∘ m)) = dSpan ℚ (range a) := by
    rw [he,range_comp,span_dlog_eq]
  let v := fun j : Option J => j.casesOn' (D ℚ K y) ((dlog ℚ ∘ a) ∘ m)
  have lind : LinearIndependent K v :=
    li.option (by rw [hspan]; exact h)
  have vspan : ⊤ ≤ Submodule.span K (range v) := by
    have eq : range v=insert (D ℚ K y) (range ((dlog ℚ ∘ a) ∘ m)) := by
      ext x
      constructor
      · rintro ⟨_|j,rfl⟩
        · exact mem_insert ..
        exact mem_insert_of_mem _ ⟨j,rfl⟩
      rintro (rfl|⟨j,rfl⟩)
      · exact ⟨none,rfl⟩
      exact ⟨some j,rfl⟩
    rw [eq,Submodule.span_insert,hspan,←full,dSpan,Set.image_insert_eq,Submodule.span_insert]
    exact le_rfl
  refine ⟨J,Fintype.ofFinite J,m,Basis.mk lind vspan,?_,?_,?_,?_⟩
  · rw [Basis.coe_mk]; rfl
  · intro i; rw [Basis.coe_mk]; rfl
  · rw [Basis.coe_mk]; exact hspan
  intro i heq
  apply li.ne_zero i
  change dlog ℚ (a (m i))=0
  rw [heq,dlog,inv_zero,zero_smul]

#print axioms basis_of_span
end
end SigmaStretchMin

/-! Freezing all the smaller primes and the initial state kills every field generator. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

namespace Sample
variable (g : Sample φ k m s t q a)
include g

lemma stop (δ : Derivation ℚ K K) (z : δ (entry q a 0)=0)
    (f : ∀ j : Fin k, δ (smalls k q a j)=0) (j : Fin k) : δ (q j)=0 := by
  have h (i) (w : i≤ k) : δ (entry q a i)=0 := by
    induction i with
    | zero => exact z
    | succ i ih =>
      rw [g.eqn w,rate δ (zero_lt_one.trans (g.primary w)) (zero_lt_one.trans (g.secondary w))
        (f ⟨i,w⟩),←entry,ih (by omega),mul_zero]
  have r : δ (min (q j) (a j))=0 := f j
  rcases le_total (q j) (a j) with p|p
  · rwa [min_eq_left p] at r
  rw [min_eq_right p] at r
  have b := h j j.isLt.le
  rw [entry,da_zero δ r] at b
  have u := zero_lt_one.trans (g.primary j.isLt)
  have v := zero_lt_one.trans (g.secondary j.isLt)
  exact (mul_eq_zero.mp b).resolve_left (by positivity)

lemma span (gen : IntermediateField.adjoin ℚ
    (insert (entry q a 0) (Set.range (fun j : Fin k => q j)))=⊤) :
    dSpan ℚ (insert (entry q a 0) (Set.range (smalls k q a)))=⊤ := by
  have key : dSpan ℚ (insert (entry q a 0) (Set.range (fun j : Fin k => q j)))=⊤ :=
    dSpan_eq_top.mpr (by rw [gen]; exact top_unique (IntermediateField.le_acl _))
  by_contra n
  obtain ⟨L,ne,le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr n)
  let δ := L.compDer (D ℚ K)
  have h : δ (entry q a 0)=0 := le (D_mem_dSpan (Set.mem_insert ..))
  have f (j : Fin k) : δ (smalls k q a j)=0 :=
    le (D_mem_dSpan (Set.mem_insert_of_mem _ (Set.mem_range_self j)))
  apply ne
  rw [←LinearMap.ker_eq_top]
  apply top_unique
  rw [←key,dSpan,Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with rfl|⟨j,rfl⟩
  · exact h
  exact g.stop δ h f j

end Sample

#print axioms Sample.stop
#print axioms Sample.span
end
end SigmaStretchMin

/-! The starting state is algebraic over the smaller primes in the model. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

theorem Sample.freeze (g : Sample φ k m s t q a) (sim : ∀ n, Similar B k (s n) (t n))
    (hv : ∀ n, H n ≤ 5*log (m n:ℝ)) (modl : Model H φ) [Algebra.EssFiniteType ℚ K]
    (dim : finrank K Ω[K⁄ℚ] ≤ 5) (gen : IntermediateField.adjoin ℚ
    (insert (entry q a 0) (Set.range (fun j : Fin k => q j)))=⊤) :
    D ℚ K (entry q a 0) ∈ dSpan ℚ (Set.range (smalls k q a)) := by
  by_contra h
  obtain ⟨I,fi,e,b,v⟩ := basis_of_span _ _ h (g.span gen)
  exact g.exclude sim hv modl dim e b v

lemma Box.run {n : ℕ} {x y : ℕ → ℕ} (g : Box k n x y) : SigmaRank.Run k n x y := by
  refine ⟨lt_of_lt_of_le (by decide) g.many,fun i h => ?_⟩
  obtain ⟨p,r,d,_⟩ := g.prime _ h.le
  obtain ⟨u,v,_⟩ := g.prime (i+1) h
  obtain ⟨l,_,b⟩ := g.size _ h.le
  refine ⟨g.scale,p,r,u,v.pos,d,l,(g.size (i+1) h).1,b,?_⟩
  apply Nat.add_right_cancel (m:=1)
  rw [←value,g.step i h,SigmaRank.nextVal]
  ring

#print axioms Sample.freeze
#print axioms Box.run
end
end SigmaStretchMin

/-! Realize all input pairs in the model, padding the last state by a trivial square. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

lemma record (obs : Faithful φ) (g : ∀ n, Box k (m n) (s n) (t n))
    {z : K} {x : Fin k → K} (ez : φ z=N u (SigmaRank.seqState s t 0))
    (ex : ∀ j : Fin k, φ (x j)=N u (fun i => s i j)) :
    ∃ q a, Sample φ k m s t q a ∧ entry q a 0=z ∧ (fun j : Fin k => q j)=x := by
  have h := fun n => (g n).run
  choose Y hy using SigmaRank.represent h ez ex
  let q (i) := if l : i < k then x ⟨i,l⟩ else 1
  let a (i) := if l : i ≤ k then Y i l/q i^2 else 0
  have t' (i) (hi : i ≤ k) : φ (entry q a i)=N u (SigmaRank.seqState s t i) := by
    have p : q i≠0 := by
      by_cases l : i < k
      · rw [show q i=x ⟨i,l⟩ by simp [q,l]]
        have e := ex ⟨i,l⟩
        exact SigmaRank.nonzero (q:=fun n => (s n i:ℚ)) e fun n =>
          Nat.cast_ne_zero.mpr ((g n).prime i hi).1.ne_zero
      simp [q,l]
    rw [entry,show a i=Y i hi/q i^2 by simp [a,hi],div_mul_cancel₀ _ (pow_ne_zero 2 p)]
    exact hy i hi
  refine ⟨q,a,⟨obs,g,?_,?_,t'⟩,φ.injective ((t' 0 (Nat.zero_le _)).trans ez.symm),?_⟩
  · intro i l
    simpa only [q,dite_eq_left l] using ex ⟨i,l⟩
  · intro i l
    simp only [a,dite_eq_left l.le,q,dite_eq_left l]
    exact SigmaRank.eval_div h ⟨i,l⟩ (hy i l.le) (ex ⟨i,l⟩)
  funext j
  simp [q,j.isLt]

#print axioms record
end
end SigmaStretchMin

/-! A nondegenerate equation over the list of smaller primes persists at almost all indices. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {u : Ultrafilter ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B : ℕ}

def listMin (k : ℕ) (x y : ℕ → ℕ) (j : Fin k) := min (x j) (y j)

theorem limit (tm : Tendsto m u atTop) (h : ∀ n, Box k (m n) (s n) (t n))
    (sim : ∀ n, Similar B k (s n) (t n)) :
    ∃ P : Family (Fin k), ∀ᶠ n in u, cuts P (value (s n) (t n) 0:ℚ)
      (fun j => (listMin k (s n) (t n) j:ℚ)) := by
  have g := fun n => (h n).run
  let H := fun i => log ((m i^5:ℕ):ℝ)
  have tp : Tendsto (fun i => m i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (m i)) tm
  have hl : Tendsto H u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tp)
  have hv (i) : H i≤ 5*log (m i:ℝ) := by
    unfold H
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  let q := fun i (j : Fin k) => s i j
  obtain ⟨K,f,cz,fg,φ,z,x,ez,ex,model,gen⟩ := makeModel hl (N u (SigmaRank.seqState s t 0)) (Z u q)
    (bounded_input hl (fun i => (g i).first)
      (fun i => log_le_nat (g i).first (g i).init.cap))
    (fun j => bounded_input hl (X:=fun i => s i j) (fun i => ((g i).range j).1)
      (fun i => log_le_nat ((g i).range j).1 ((g i).range j).2.1))
  have dim := SigmaRank.dimension g ez ex hv model gen
  obtain ⟨lo,ord,obs⟩ := order_field φ
  obtain ⟨p,a,G,eq,rfl⟩ := record obs h ez ex
  rw [←eq] at gen
  obtain ⟨P,hP⟩ := equation (G.freeze sim hv model dim gen)
  exact ⟨P,transfer_equation P φ _ _ (fun n => value (s n) (t n) 0)
    (fun n => listMin k (s n) (t n)) (G.term 0 (Nat.zero_le _)) G.choice hP⟩

#print axioms limit
end
end SigmaStretchMin

/-! One finite set of equations, chosen uniformly for all scales. Specialization in the smaller primes must be nonzero. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {u : Ultrafilter ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B : ℕ}

theorem uniform (k B : ℕ) :
    ∃ F : Finset (Family (Fin k)), ∃ T : ℕ, ∀ n> T, ∀ x y : ℕ → ℕ,
      Box k n x y → Similar B k x y → hit F (value x y 0) (listMin k x y) := by
  obtain ⟨f,hf⟩ := enumerate (Fin k)
  by_contra! bad
  choose m hi s t g sim no using fun n : ℕ => bad ((range (n+1)).image f) n
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto m u atTop := tendsto_atTop_mono (fun i => (hi i).le) tl
  obtain ⟨P,hP⟩ := limit tm g sim
  obtain ⟨j,rfl⟩ := hf P
  obtain ⟨i,r,l⟩ := (hP.and (tl.eventually (eventually_ge_atTop j))).exists
  exact no i ⟨f j,mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le l)),r⟩

theorem equations (k B : ℕ) :
    ∃ F : Finset (Family (Fin k)), ∀ (n : ℕ) (x y : ℕ → ℕ),
      Box k n x y → Similar B k x y → hit F (value x y 0) (listMin k x y) := by
  obtain ⟨F,T,h⟩ := uniform k B
  refine ⟨F ∪ (range (T^5+1)).image (pin (Fin k)),?_⟩
  intro n x y g sim
  rcases lt_or_ge T n with l|l
  · obtain ⟨P,e,r⟩ := h n l x y g sim
    exact ⟨P,mem_union_left _ e,r⟩
  have v : value x y 0 ≤ T^5 :=
    (g.size 0 (Nat.zero_le _)).2.2.trans (Nat.pow_le_pow_left l 5)
  exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le v))),
    pin_cuts _ _⟩

theorem fibers (k B : ℕ) : ∃ C : ℕ, ∀ (r : Fin k → ℕ) (S : Finset ℕ),
    (∀ w∈S, ∃ (n : ℕ) (x y : ℕ → ℕ), Box k n x y ∧ Similar B k x y ∧
      listMin k x y=r ∧ value x y 0=w) → S.card ≤ C := by
  obtain ⟨F,h⟩ := equations k B
  refine ⟨degreeCost F,?_⟩
  intro r S g
  apply hit_card F r
  intro w hw
  obtain ⟨n,x,y,b,s',rfl,rfl⟩ := g w hw
  exact h n x y b s'

#print axioms uniform
#print axioms equations
#print axioms fibers
end
end SigmaStretchMin

/-! The same second-derivative test excludes any multiplier fixed by the derivation. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {k : ℕ} {q a : ℕ → K} {δ : Derivation ℚ K K} {b x y : K}

lemma parallel_fixed (δ : Derivation ℚ K K) (hb : δ b=0) (w : 2*x+1=b*y) (px : δ x≠0) (py : δ y≠0) :
    2*δ (δ x)/δ x=2*δ (δ y)/δ y := by
  have z : δ (2:K)=0 := by simpa using δ.map_natCast 2
  have k := congrArg δ w
  simp only [map_add,δ.leibniz,smul_eq_mul,z,δ.map_one_eq_zero,hb,mul_zero,
    add_zero] at k
  have e := congrArg δ k
  simp only [δ.leibniz,smul_eq_mul,z,hb,mul_zero,add_zero] at e
  rw [div_eq_div_iff px py]
  linear_combination δ y * e - δ (δ y) * k

lemma Track.separate_fixed (r : Track δ k q a) (i j : ℕ) (h : i < k) (v : j < k) (f : a i < q i) (g : a j < q j)
    (ne : i ≠ j) (hb : δ b=0) : 2*q i+1 ≠ b*q j := by
  intro e
  obtain ⟨_,x,p⟩ := r.free i h f
  obtain ⟨_,y,t⟩ := r.free j v g
  have u := p.trans ((parallel_fixed δ hb e x y).trans t.symm)
  rcases lt_or_gt_of_ne ne with l|l
  · exact (r.mono i j l v.le).ne u
  exact (r.mono j i l h.le).ne u.symm

lemma Track.apart_fixed (r : Track δ k q a) (i j : ℕ) (h : i < k) (v : j < k)
    (f : a i < q i) (g : a j < q j) (hb : δ b=0) : a i+1 ≠ b*q j := by
  intro e
  have n : b≠0 := by
    intro u
    rw [u,zero_mul] at e
    linarith [r.apos i h]
  have w := congrArg δ e
  simp only [map_add,δ.leibniz,smul_eq_mul,(r.free i h f).1,δ.map_one_eq_zero,hb,mul_zero,
    add_zero] at w
  exact (r.free j v g).2.1 ((mul_eq_zero.mp w.symm).resolve_left n)

#print axioms parallel_fixed
#print axioms Track.separate_fixed
#print axioms Track.apart_fixed
end
end SigmaStretchMin

/-! Use an extra coordinate for a quotient witnessing cancellation. A clean sequence can take that coordinate to be zero. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

def append {R : Type} (b : R) (x : Fin k → R) (j : Option (Fin k)) := j.elim b x

open Set in
lemma subset_ex (b : K) (x : Fin k → K) :
    dSpan ℚ (Set.range x) ≤ dSpan ℚ (Set.range (append b x)) := by
  apply Submodule.span_mono
  apply Set.image_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨some j,rfl⟩

theorem Sample.clean_freeze (g : Sample φ k m s t q a) (clean : ∀ᶠ n in u, Clean k (s n) (t n))
    (hv : ∀ n, H n ≤ 5*log (m n:ℝ)) (modl : Model H φ) [Algebra.EssFiniteType ℚ K]
    (dim : finrank K Ω[K⁄ℚ] ≤ 5) (gen : IntermediateField.adjoin ℚ
    (insert (entry q a 0) (Set.range (fun j : Fin k => q j)))=⊤) :
    D ℚ K (entry q a 0) ∈ dSpan ℚ (Set.range (smalls k q a)) := by
  by_contra h
  obtain ⟨I,fi,e,b,v⟩ := basis_of_span _ _ h (g.span gen)
  rw [Module.finrank_eq_card_basis b,Fintype.card_option] at dim
  let δ := (column b).compDer (D ℚ K)
  have r := g.to_track δ v.dy v.dc
  refine budget g.box hv modl clean e (by omega) b
    (fun l => chart (smalls k q a) e (side (entry q a 0) (entry q a k) l))
    (side (1/entry q a 0) (δ (entry q a k)/entry q a k)) ?_ (g.coords e) (g.dets r)
  intro l
  rw [v.jac]
  cases l
  · simp only [side,v.dy]
  rfl

theorem Sample.with_extra (g : Sample φ k m s t q a)
    (gen : IntermediateField.adjoin ℚ
      (insert (entry q a 0) (Set.range (fun j : Fin k => q j)))=⊤)
    (b : K) (h : ∀ δ : Derivation ℚ K K, Track δ k q a → δ b=0 → False) :
    D ℚ K (entry q a 0) ∈ dSpan ℚ (Set.range (append b (smalls k q a))) := by
  have full : dSpan ℚ (insert (entry q a 0) (Set.range (append b (smalls k q a))))=⊤ := by
    apply top_unique
    rw [←g.span gen,dSpan,dSpan]
    apply Submodule.span_mono
    apply Set.image_mono
    apply Set.insert_subset_insert
    rintro _ ⟨j,rfl⟩
    exact ⟨some j,rfl⟩
  by_contra ne
  obtain ⟨I,fi,e,d,v⟩ := basis_of_span _ _ ne full
  let δ := (column d).compDer (D ℚ K)
  exact h δ (g.to_track δ v.dy fun j => v.dc (some j)) (v.dc none)

#print axioms subset_ex
#print axioms Sample.clean_freeze
#print axioms Sample.with_extra
end
end SigmaStretchMin

/-! If the large square bases do cancel, record one quotient. It need not be bounded as the scale grows. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}

def Marker (k : ℕ) (x y : ℕ → ℕ) (b : ℕ) :=
  (Clean k x y ∧ b=0) ∨
    ∃ i j : Fin k, y i < x i ∧ y j < x j ∧
      (y i+1=b*x j ∨ 2*x i+1=b*x j)

lemma marker_exists (k : ℕ) (x y : ℕ → ℕ) : ∃ b, Marker k x y b := by
  by_cases c : Clean k x y
  · exact ⟨0,.inl ⟨c,rfl⟩⟩
  unfold Clean at c
  push Not at c
  obtain ⟨i,h,j,l,u,v,p⟩ := c
  by_cases d : x j ∣ y i+1
  · obtain ⟨b,w⟩ := d
    exact ⟨b,.inr ⟨⟨i,h⟩,⟨j,l⟩,u,v,.inl (w.trans (mul_comm _ _))⟩⟩
  obtain ⟨b,w⟩ := p d
  exact ⟨b,.inr ⟨⟨i,h⟩,⟨j,l⟩,u,v,.inr (w.trans (mul_comm _ _))⟩⟩

lemma multiplier {x y : K} {X Y w : ℕ → ℕ}
    (ex : φ x=N u X) (ey : φ y=N u Y) (py : ∀ i, 0 < Y i)
    (l : ℕ) (e : ∀ᶠ n in u, l*X n+1=w n*Y n) :
    φ ((l*x+1)/y)=N u w := by
  have h := N_eq e
  have a := natural u φ 1
  rw [Nat.cast_one,map_one] at a
  rw [N_add,N_mul,N_mul,←a] at h
  rw [map_div₀,map_add,map_mul,ex,ey,natural u φ l,map_one,h,mul_div_cancel_right₀ _ (N_ne u py)]

#print axioms marker_exists
#print axioms multiplier
end
end SigmaStretchMin

/-! Freeze the recorded quotient along with the smaller primes in the cancellation case. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B i j : ℕ}
variable {q a : ℕ → K} {H : ℕ → ℝ}
variable {w : ℕ → ℕ}

theorem Sample.selection (g : Sample φ k m s t q a)
    (mark : ∀ n, Marker k (s n) (t n) (w n))
    (hv : ∀ n, H n ≤ 5*log (m n:ℝ)) (modl : Model H φ) [Algebra.EssFiniteType ℚ K]
    (dim : finrank K Ω[K⁄ℚ] ≤ 5) (gen : IntermediateField.adjoin ℚ
    (insert (entry q a 0) (Set.range (fun j : Fin k => q j)))=⊤) :
    ∃ b, φ b=N u w ∧ D ℚ K (entry q a 0) ∈ dSpan ℚ (Set.range (append b (smalls k q a))) := by
  have h : ∀ᶠ n in u, Marker k (s n) (t n) (w n) := .of_forall mark
  unfold Marker at h
  rcases Ultrafilter.eventually_or.mp h with clean|c
  · refine ⟨(0:ℕ), (natural u φ 0).trans (N_eq (clean.mono fun _ p => p.2.symm)),?_⟩
    exact subset_ex _ _ (g.clean_freeze (clean.mono fun _ p => p.1) hv modl dim gen)
  obtain ⟨i,h₁⟩ := Ultrafilter.eventually_exists_iff.mp c
  obtain ⟨j,h₂⟩ := Ultrafilter.eventually_exists_iff.mp h₁
  have r := (g.obs _ _ _ _ (g.coeff _ i.isLt) (g.base _ i.isLt)).mpr (h₂.mono fun _ p => p.1)
  have f := (g.obs _ _ _ _ (g.coeff _ j.isLt) (g.base _ j.isLt)).mpr (h₂.mono fun _ p => p.2.1)
  have py := fun n => ((g.box n).prime j j.isLt.le).1.pos
  have ny := (zero_lt_one.trans (g.primary j.isLt)).ne'
  rcases Ultrafilter.eventually_or.mp (h₂.mono fun _ p => p.2.2) with l|l
  · have e := multiplier (g.coeff _ i.isLt) (g.base _ j.isLt) py 1
      (w:=w) (by simpa only [one_mul] using l)
    rw [Nat.cast_one,one_mul] at e
    refine ⟨_,e,g.with_extra gen _ ?_⟩
    intro δ t' d
    exact t'.apart_fixed _ _ i.isLt j.isLt r f d (div_mul_cancel₀ _ ny).symm
  have ne : i.val≠j.val := by
    intro p
    have eq := Fin.ext p
    subst j
    obtain ⟨n,z⟩ := l.exists
    exact not_two_self ((g.box n).prime _ i.isLt.le).1 ⟨_,z.trans (mul_comm _ _)⟩
  have e := multiplier (g.base _ i.isLt) (g.base _ j.isLt) py 2 l
  rw [Nat.cast_ofNat] at e
  refine ⟨_,e,g.with_extra gen _ ?_⟩
  intro δ t' d
  exact t'.separate_fixed _ _ i.isLt j.isLt r f ne d (div_mul_cancel₀ _ ny).symm

#print axioms Sample.selection
end
end SigmaStretchMin

/-! A finite system of nondegenerate equations for the initial state, allowing one auxiliary integer. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {u : Ultrafilter ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {k B : ℕ}
variable {w : ℕ → ℕ}

theorem limit_marked (tm : Tendsto m u atTop) (h : ∀ n, Box k (m n) (s n) (t n))
    (mark : ∀ n, Marker k (s n) (t n) (w n)) :
    ∃ P : Family (Option (Fin k)), ∀ᶠ n in u, cuts P (value (s n) (t n) 0:ℚ)
      (fun j => ((append (w n) (listMin k (s n) (t n)) j:ℕ):ℚ)) := by
  have g := fun n => (h n).run
  let H := fun i => log ((m i^5:ℕ):ℝ)
  have tp : Tendsto (fun i => m i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (m i)) tm
  have hl : Tendsto H u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tp)
  have hv (i) : H i≤ 5*log (m i:ℝ) := by
    unfold H
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  let q := fun i (j : Fin k) => s i j
  obtain ⟨K,f,cz,fg,φ,z,x,ez,ex,model,gen⟩ := makeModel hl (N u (SigmaRank.seqState s t 0)) (Z u q)
    (bounded_input hl (fun i => (g i).first)
      (fun i => log_le_nat (g i).first (g i).init.cap))
    (fun j => bounded_input hl (X:=fun i => s i j) (fun i => ((g i).range j).1)
      (fun i => log_le_nat ((g i).range j).1 ((g i).range j).2.1))
  have dim := SigmaRank.dimension g ez ex hv model gen
  obtain ⟨lo,ord,obs⟩ := order_field φ
  obtain ⟨p,a,G,eq,rfl⟩ := record obs h ez ex
  rw [←eq] at gen
  obtain ⟨b,e,u'⟩ := G.selection mark hv model dim gen
  obtain ⟨P,hP⟩ := equation u'
  refine ⟨P,transfer_equation P φ _ _ (fun n => value (s n) (t n) 0)
    (fun n => append (w n) (listMin k (s n) (t n))) (G.term 0 (Nat.zero_le _)) ?_ hP⟩
  rintro (_|j)
  · exact e
  exact G.choice j

theorem uniform_marked (k : ℕ) :
    ∃ F : Finset (Family (Option (Fin k))), ∃ T : ℕ, ∀ n> T, ∀ x y : ℕ → ℕ, ∀ b : ℕ,
      Box k n x y → Marker k x y b → hit F (value x y 0) (append b (listMin k x y)) := by
  obtain ⟨f,hf⟩ := enumerate (Option (Fin k))
  by_contra! bad
  choose m hi s t w g mark no using fun n : ℕ => bad ((range (n+1)).image f) n
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto m u atTop := tendsto_atTop_mono (fun i => (hi i).le) tl
  obtain ⟨P,hP⟩ := limit_marked tm g mark
  obtain ⟨j,rfl⟩ := hf P
  obtain ⟨i,r,l⟩ := (hP.and (tl.eventually (eventually_ge_atTop j))).exists
  exact no i ⟨f j,mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le l)),r⟩

theorem marked_equations (k : ℕ) :
    ∃ F : Finset (Family (Option (Fin k))), ∀ (n : ℕ) (x y : ℕ → ℕ) (b : ℕ),
      Box k n x y → Marker k x y b → hit F (value x y 0) (append b (listMin k x y)) := by
  obtain ⟨F,T,h⟩ := uniform_marked k
  refine ⟨F ∪ (range (T^5+1)).image (pin (Option (Fin k))),?_⟩
  intro n x y b g mark
  rcases lt_or_ge T n with l|l
  · obtain ⟨P,e,r⟩ := h n l x y b g mark
    exact ⟨P,mem_union_left _ e,r⟩
  have v : value x y 0 ≤ T^5 :=
    (g.size 0 (Nat.zero_le _)).2.2.trans (Nat.pow_le_pow_left l 5)
  exact ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le v))),
    pin_cuts _ _⟩

#print axioms limit_marked
#print axioms uniform_marked
#print axioms marked_equations
end
end SigmaStretchMin

/-! The ratio of any two states in a fixed segment differs from one by O(1/m). -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

lemma step_bound (h : m ≤ x) (t : m ≤ y) :
    m*(y*x+x^2+y+x) ≤ 4*(y*x^2) := by
  have r : m*(y*x) ≤ y*x^2 := by
    simpa only [show x*(y*x)=y*x^2 by ring] using Nat.mul_le_mul_right (y*x) h
  have s := Nat.mul_le_mul_right (x^2) t
  have v : m*y ≤ y*x^2 := (Nat.mul_le_mul_right y
    (h.trans (Nat.le_self_pow (by decide : 2≠0) x))).trans_eq (mul_comm _ _)
  have u : m*x ≤ y*x^2 :=
    (Nat.mul_le_mul t (Nat.le_self_pow (by decide : 2≠0) x))
  simp only [mul_add]
  omega

lemma step_compose (p : 0 < m) (d : 0 < x) :
    (m+4)*(m+x) ≤ m*(m+9*x) := by
  have f := Nat.le_mul_of_pos_left x p
  have g := Nat.le_mul_of_pos_right m d
  nlinarith

namespace Box
variable (g : Box k m q a)
include g

lemma one_step (l : i < k) :
    value q a i ≤ value q a (i+1) ∧ m*value q a (i+1) ≤ (m+4)*value q a i := by
  have h : value q a (i+1)=value q a i+(a i*q i+q i^2+a i+q i) := by
    apply Nat.add_right_cancel (m:=1)
    rw [g.step _ l,value]
    ring
  rw [h,mul_add m,add_mul]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left
    (step_bound (g.size _ l.le).1.le (g.size _ l.le).2.1.le) _⟩

lemma same_scale (u : i ≤ k) (v : j ≤ k) :
    m*value q a i ≤ (m+9^k)*value q a j := by
  have lo : value q a 0 ≤ value q a j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (g.one_step v).1
  have hi : m*value q a i ≤ (m+9^i)*value q a 0 := by
    induction i with
    | zero => exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    | succ i ih =>
      apply Nat.le_of_mul_le_mul_left _ g.big
      calc
        _ ≤ m*((m+4)*value q a i) := Nat.mul_le_mul_left _ (g.one_step u).2
        _ = (m+4)*(m*value q a i) := by ring
        _ ≤ (m+4)*((m+9^i)*value q a 0) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = ((m+4)*(m+9^i))*value q a 0 := by ring
        _ ≤ (m*(m+9*(9^i)))*value q a 0 :=
            Nat.mul_le_mul_right _ (step_compose g.big (by positivity))
        _ = _ := by ring
  exact hi.trans (Nat.mul_le_mul (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide : 0 < 9) u) m) lo)
end Box

#print axioms step_bound
#print axioms step_compose
#print axioms Box.one_step
#print axioms Box.same_scale
end
end SigmaStretchMin

/-! Uniform coarse estimates for potential cancellation quotients. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

def width (k : ℕ) := 3*9^k+1

namespace Box
variable (g : Box k m q a)
include g

lemma coarse (u : i ≤ k) (v : j ≤ k) :
    value q a i ≤ (1+9^k)*value q a j := by
  apply Nat.le_of_mul_le_mul_left _ g.big
  rw [←mul_assoc]
  exact (g.same_scale u v).trans (Nat.mul_le_mul_right _
    (by rw [mul_add,mul_one]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ g.big) _))

lemma small_quotient (u : i < k) (v : j < k) (p : a i < q i) (r : a j < q j)
    (e : a i+1=w*q j) : w ≤ width k := by
  have y := (g.prime j v.le).1.pos
  have h : a i ≤ (1+9^k)*q j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    calc
      _ = a i*(a i)^2 := by ring
      _ ≤ value q a i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p.le 2)
      _ ≤ (1+9^k)*value q a j := g.coarse u.le v.le
      _ ≤ (1+9^k)*(q j)^3 := Nat.mul_le_mul_left _ (by
        rw [value,show q j^3=q j*q j^2 by ring]
        exact Nat.mul_le_mul_right _ r.le)
      _ ≤ _ := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3≠0) _)
  apply Nat.le_of_mul_le_mul_right _ y
  rw [←e]
  apply (Nat.add_le_add h y).trans
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by
    unfold width
    have : 0 < 9^k := by positivity
    omega)

lemma max_base (u : i ≤ k) : q i ≤ m^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ g.big
  rw [show m*(m^2)^2=m^5 by ring]
  exact (Nat.mul_le_mul_right _ (g.size i u).2.1.le).trans (g.size i u).2.2

lemma big_quotient (u : i < k) (v : j < k) (e : 2*q i+1=w*q j) : w ≤ 3*m := by
  have t := (g.size j v.le).1
  apply Nat.le_of_mul_le_mul_right _ g.big
  calc
    _ ≤ w*q j := Nat.mul_le_mul_left _ t.le
    _ = 2*q i+1 := e.symm
    _ ≤ 3*m^2 := by have := g.max_base u.le; have : 0 < m^2 := pow_pos g.big _; omega
    _ = _ := by ring

end Box

#print axioms Box.coarse
#print axioms Box.small_quotient
#print axioms Box.max_base
#print axioms Box.big_quotient
end
end SigmaStretchMin

/-! Compare a potentially large quotient with the central value obtained by equating the two states. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

lemma edge_lower (bound : w ≤ 3*m) (py : 0 < y) (e : 2*x+1=w*y) :
    (w-width k)*(m+9^k)*y ≤ 2*m*x := by
  rcases le_or_gt w (width k) with u|u
  · rw [Nat.sub_eq_zero_of_le u]
    simp
  have h : (w-width k)*(m+9^k)+m ≤ w*m := by
    have t := Nat.sub_add_cancel u.le
    have r := Nat.mul_le_mul_right (9^k) bound
    have s := congrArg (fun j => j*(m+9^k)) t
    unfold width at *
    nlinarith [Nat.zero_le ((9^k)^2)]
  have p := Nat.mul_le_mul_right y h
  rw [add_mul,mul_right_comm w m y,←e] at p
  nlinarith [Nat.le_mul_of_pos_right m py]

lemma edge_upper (bound : w ≤ 3*m) (y : ℕ) (e : 2*x+1=w*y) :
    2*(m+9^k)*x ≤ (w+width k)*m*y := by
  have h : w*(m+9^k) ≤ (w+width k)*m := by
    unfold width
    nlinarith [Nat.mul_le_mul_right (9^k) bound]
  calc
    _ = (m+9^k)*(2*x) := by ring
    _ ≤ (m+9^k)*(2*x+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = w*(m+9^k)*y := by rw [e]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

lemma scale_square {X Y : ℕ} (h : m*X ≤ (m+d)*Y) :
    m^2*X ≤ (m+d)^2*Y := by
  rw [sq,sq,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul (Nat.le_add_right _ _) h

#print axioms edge_lower
#print axioms edge_upper
#print axioms scale_square
end
end SigmaStretchMin

/-! A cancellation quotient lies in a fixed-width interval around the square root of the ratio of coefficients. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

namespace Box
variable (g : Box k m q a)
include g

lemma bracket (u : i < k) (v : j < k) (e : 2*q i+1=w*q j) :
    (w-width k)^2*a i ≤ 4*a j ∧ 4*a j ≤ (w+width k)^2*a i := by
  have t := g.big_quotient u v e
  have p := g.big
  have y := (g.prime j v.le).1.pos
  constructor
  · have h := edge_lower (k:=k) t y e
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (m+9^k)^2*q j^2 by positivity)
    calc
      _ = ((w-width k)*(m+9^k)*q j)^2*a i := by ring
      _ ≤ (2*m*q i)^2*a i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
      _ = 4*(m^2*value q a i) := by unfold value; ring
      _ ≤ 4*((m+9^k)^2*value q a j) :=
        Nat.mul_le_mul_left _ (scale_square (g.same_scale u.le v.le))
      _ = _ := by unfold value; ring
  have h := edge_upper (k:=k) t _ e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2*q j^2 by positivity)
  calc
    _ = 4*(m^2*value q a j) := by unfold value; ring
    _ ≤ 4*((m+9^k)^2*value q a i) :=
      Nat.mul_le_mul_left _ (scale_square (g.same_scale v.le u.le))
    _ = (2*(m+9^k)*q i)^2*a i := by unfold value; ring
    _ ≤ ((w+width k)*m*q j)^2*a i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = _ := by ring

end Box

def center (x y : ℕ) := Nat.sqrt (4*y/x)

lemma bracket_center (p : 0 < x)
    (h : (w-d)^2*x ≤ 4*y ∧ 4*y ≤ (w+d)^2*x) :
    center x y-d ≤ w ∧ w ≤ center x y+d := by
  have l : w-d ≤ center x y := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le p).mpr h.1)
  have r : center x y ≤ w+d := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    apply Nat.le_of_mul_le_mul_right _ p
    exact ((Nat.le_div_iff_mul_le p).mp (Nat.sqrt_le' _)).trans h.2
  omega

#print axioms Box.bracket
#print axioms bracket_center
end
end SigmaStretchMin

/-! The list of possible extra integers is built only from the prescribed minima. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

def window (d z : ℕ) := Icc (z-d) (z+d)

lemma window_card (d z : ℕ) : (window d z).card ≤ 2*d+1 := by
  rw [window,Nat.card_Icc]
  omega

def choices (r : Fin k → ℕ) :=
  range (width k+1) ∪ (univ : Finset (Fin k × Fin k)).biUnion
    fun p => window (width k) (center (r p.1) (r p.2))

def quota (k : ℕ) := width k+1+k*k*(2*width k+1)

lemma choices_card (r : Fin k → ℕ) : (choices r).card ≤ quota k := by
  refine (card_union_le _ _).trans (Nat.add_le_add (le_of_eq (card_range _))
    (card_biUnion_le.trans ?_))
  calc
    _ ≤ ∑ _p : Fin k × Fin k, (2*width k+1) := sum_le_sum fun _ _ => window_card _ _
    _ = _ := by simp

lemma Box.in_choices (g : Box k m q a) (p : Marker k q a w) :
    w ∈ choices (listMin k q a) := by
  unfold choices
  rcases p with ⟨_,rfl⟩|⟨i,j,f,l,u|u⟩
  · exact mem_union_left _ (mem_range.mpr (Nat.succ_pos _))
  · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le
      (g.small_quotient i.isLt j.isLt f l u)))
  apply mem_union_right
  refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
  simp only [window,mem_Icc,listMin,min_eq_right f.le,min_eq_right l.le]
  exact bracket_center (g.prime i i.isLt.le).2.1.pos (g.bracket i.isLt j.isLt u)

#print axioms window_card
#print axioms choices_card
#print axioms Box.in_choices
end
end SigmaStretchMin

/-! A bounded list of possible starting states, uniform even when the ambient scale varies. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

variable {A : Type}

def evaluations (P : Family A) (r : A → ℕ) :=
  ((specialize P (fun j => (r j:ℚ))).roots.toFinset).image fun t => t.num.natAbs

lemma evaluations_card (P : Family A) (r : A → ℕ) :
    (evaluations P r).card ≤ P.natDegree :=
  card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))

def candidates (F : Finset (Family A)) (r : A → ℕ) :=
  F.biUnion fun P => evaluations P r

lemma candidates_card (F : Finset (Family A)) (r : A → ℕ) :
    (candidates F r).card ≤ degreeCost F :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => evaluations_card _ _)

lemma candidates_mem {F : Finset (Family A)} {r : A → ℕ}
    (h : hit F w r) : w ∈ candidates F r := by
  obtain ⟨P,hP,n,z⟩ := h
  refine mem_biUnion.mpr ⟨P,hP,mem_image.mpr ⟨(w:ℚ),?_,by simp⟩⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots n).mpr z)

theorem seeds (k : ℕ) :
    ∃ C : ℕ, ∀ r : Fin k → ℕ, ∃ S : Finset ℕ, S.card ≤ C ∧
      ∀ (m : ℕ) (q a : ℕ → ℕ), Box k m q a → listMin k q a=r → value q a 0 ∈ S := by
  obtain ⟨F,h⟩ := marked_equations k
  refine ⟨quota k*degreeCost F,fun r => ⟨(choices r).biUnion (fun b => candidates F (append b r)),
    card_biUnion_le.trans ?_,?_⟩⟩
  · calc
      _ ≤ ∑ _b ∈ choices r, degreeCost F := sum_le_sum fun _ _ => candidates_card _ _
      _ = (choices r).card*degreeCost F := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (choices_card r)
  intro m q a g e
  subst r
  obtain ⟨b,u⟩ := marker_exists k q a
  exact mem_biUnion.mpr ⟨b,g.in_choices u,candidates_mem (h m q a b g u)⟩

theorem all_fibers (k : ℕ) : ∃ C : ℕ, ∀ (r : Fin k → ℕ) (S : Finset ℕ),
    (∀ w∈S, ∃ (m : ℕ) (q a : ℕ → ℕ),
      Box k m q a ∧ listMin k q a=r ∧ value q a 0=w) → S.card ≤ C := by
  obtain ⟨C,h⟩ := seeds k
  refine ⟨C,fun r S f => ?_⟩
  obtain ⟨T,a,b⟩ := h r
  apply le_trans _ a
  apply card_le_card
  intro v hv
  obtain ⟨m,q,y,g,e,rfl⟩ := f v hv
  exact b m q y g e

#print axioms evaluations_card
#print axioms candidates_card
#print axioms candidates_mem
#print axioms seeds
#print axioms all_fibers
end
end SigmaStretchMin

/-! Unique recovery of the entire finite prime chain from its initial state. -/

namespace SigmaStretchMin
noncomputable section
open Finset
open scoped Classical

variable {I : Type} {k m i j d w x y : ℕ} {q a : ℕ → ℕ}

lemma identify {u v : ℕ} (p : x.Prime) (r : u.Prime) (t : v.Prime)
    (h : y*x^2=v*u^2) : x=u ∧ y=v := by
  have w : x^2 ∣ v*u^2 := h ▸ dvd_mul_left _ _
  have d : x ∣ u := by
    rcases p.dvd_mul.mp (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) w) with l|l
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq p t).mp l
      rw [sq x] at w
      exact p.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left p.pos w)
    exact p.dvd_of_dvd_pow l
  obtain rfl := (Nat.prime_dvd_prime_iff_eq p r).mp d
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (pow_pos p.pos _) h⟩

def path (k : ℕ) (q a : ℕ → ℕ) (i : Fin (k+1)) := (q i,a i)

lemma Box.agree {p b : ℕ → ℕ} (g : Box k m q a) (h : Box k d p b)
    (e : value q a 0=value p b 0) : path k q a=path k p b := by
  have f (j) (l : j ≤ k) (u : value q a j=value p b j) : q j=p j ∧ a j=b j :=
    identify (g.prime j l).1 (h.prime j l).1 (h.prime j l).2.1 u
  have v (j) (l : j ≤ k) : value q a j=value p b j := by
    induction j with
    | zero => exact e
    | succ j ih =>
      have r := f j (by omega) (ih (by omega))
      apply Nat.add_right_cancel (m:=1)
      rw [g.step j l,h.step j l,r.1,r.2]
  funext j
  have t := f j (Nat.le_of_lt_succ j.isLt) (v j (Nat.le_of_lt_succ j.isLt))
  exact Prod.ext t.1 t.2

theorem chains (k : ℕ) :
    ∃ C : ℕ, ∀ (r : Fin k → ℕ) (S : Finset (Fin (k+1) → ℕ × ℕ)),
      (∀ z∈S, ∃ m q a, Box k m q a ∧ listMin k q a=r ∧ path k q a=z) → S.card ≤ C := by
  obtain ⟨C,h⟩ := seeds k
  refine ⟨C,fun r S g => ?_⟩
  obtain ⟨T,l,w⟩ := h r
  let f (z : Fin (k+1) → ℕ × ℕ) := (z 0).2*(z 0).1^2
  refine le_trans (card_le_card_of_injOn f ?_ ?_) l
  · intro z hz
    obtain ⟨m,q,a,u,v,rfl⟩ := g z hz
    exact w m q a u v
  intro z hz z' hz' t
  obtain ⟨m,q,a,u,_,rfl⟩ := g z hz
  obtain ⟨d,p,b,v,_,rfl⟩ := g z' hz'
  exact u.agree v t

#print axioms identify
#print axioms Box.agree
#print axioms chains
end
end SigmaStretchMin
