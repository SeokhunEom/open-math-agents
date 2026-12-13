import SigmaExtensionAll
import SigmaDominant

/-! An upper bound on the translation and lower and upper bounds on the denominator and numerator of a word. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}

lemma price_step (h : 1< n) (l : n≤ B) :
    price n+B^3*n ≤ B^3*σ 1 n := by
  have u : price n≤ B^3 := calc
    price n ≤ B*B^2 := Nat.mul_le_mul l
      ((Nat.sub_le (σ 1 n) 1).trans ((sigma_bound n).trans (Nat.pow_le_pow_left l _)))
    _ = _ := by ring
  nlinarith only [u,Nat.mul_le_mul_left (B^3) (sigma_ge h)]

lemma bounds (h : Bounded c B) (gt : ∀ i,1< c i) (i d : ℕ) :
    2^d ≤ bottom c i d ∧ topCoeff c i d ≤ (B^2)^d ∧
    bias c i d+B^3*bottom c i d ≤ B^3*topCoeff c i d := by
  induction d with
  | zero => simp [bottom,topCoeff,bias]
  | succ d ih =>
    rw [bottom,topCoeff,bias,pow_succ,pow_succ]
    have s := (h (i+d)).2
    refine ⟨Nat.mul_le_mul ih.1 (gt _),Nat.mul_le_mul ih.2.1
      ((sigma_bound _).trans (Nat.pow_le_pow_left s _)),?_⟩
    have h1 := Nat.mul_le_mul_left (σ 1 (c (i+d))) ih.2.2
    have h2 := Nat.mul_le_mul_left (bottom c i d) (price_step (gt _) s)
    nlinarith only [h1,h2]

#print axioms price_step
#print axioms bounds
end
end SigmaPeriod

/-! Splitting a word into its prefix and suffix gives the exact composition law. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}

lemma split (c : ℕ → ℕ) (i n d : ℕ) :
    bottom c i (n+d) = bottom c i n*bottom c (i+n) d ∧
    topCoeff c i (n+d) = topCoeff c i n*topCoeff c (i+n) d ∧
    bias c i (n+d) =
      topCoeff c (i+n) d*bias c i n+bottom c i n*bias c (i+n) d := by
  induction d with
  | zero => simp [bottom,topCoeff,bias]
  | succ d ih =>
    rw [show n+d.succ=(n+d)+1 from rfl]
    simp only [bottom,topCoeff,bias,ih.1,ih.2.1,ih.2.2,←Nat.add_assoc i n d]
    refine ⟨?_,?_,?_⟩ <;> ring

def Agree (c f : ℕ → ℕ) (i j n : ℕ) := ∀ k< n, c (i+k)=f (j+k)

lemma equal_prefix (g : Agree c f i j n) :
    bottom c i n=bottom f j n ∧ topCoeff c i n=topCoeff f j n ∧ bias c i n=bias f j n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,v,w⟩ := ih fun k l => g k (by omega)
    simp only [bottom,topCoeff,bias,u,v,w,g n (by omega),and_true]

lemma first (c : ℕ → ℕ) (i d : ℕ) :
    bottom c i (d+1) = c i*bottom c (i+1) d ∧
    topCoeff c i (d+1) = σ 1 (c i)*topCoeff c (i+1) d ∧
    bias c i (d+1) = topCoeff c (i+1) d*price (c i)+c i*bias c (i+1) d := by
  have s := split c i 1 d
  simpa only [Nat.add_comm 1 d,show bottom c i 1=c i by simp [bottom],
    show topCoeff c i 1=σ 1 (c i) by simp [topCoeff],
    show bias c i 1=price (c i) by simp [bias,bottom]] using s

#print axioms split
#print axioms equal_prefix
#print axioms first
end
end SigmaPeriod

/-! Recover a word by successive gcd and cancellation. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
structure Law (c : ℕ → ℕ) (B : ℕ) : Prop where
  adm : Admits c
  b : Bounded c B
  gt : ∀ i, 1< c i
  clean : Clean c

lemma Law.gcd (g : Law c B) (i d : ℕ) :
    (bias c i (d+1)).gcd (bottom c i (d+1))=c i :=
  (g.adm.content g.b g.clean i d).1

lemma decode (g : Law c B) (w : Law f B)
    (eb : bottom c i d=bottom f j d) (et : topCoeff c i d=topCoeff f j d)
    (ez : bias c i d=bias f j d) : Agree c f i j d := by
  induction d generalizing i j with
  | zero => exact fun _ a => False.elim ((Nat.not_lt_zero _) a)
  | succ d ih =>
    have e : c i=f j := by rw [←g.gcd i d,←w.gcd j d,eb,ez]
    have a := first c i d
    have b := first f j d
    rw [a.1,b.1,←e] at eb
    rw [a.2.1,b.2.1,←e] at et
    have ep := (g.b i).1
    have d1 := Nat.eq_of_mul_eq_mul_left ep eb
    have d2 := Nat.eq_of_mul_eq_mul_left (sigma_pos 1 _ ep.ne') et
    rw [a.2.2,b.2.2,←e,d2] at ez
    have d3 := Nat.eq_of_mul_eq_mul_left ep (Nat.add_left_cancel ez)
    have t := ih d1 d2 d3
    intro l hl
    cases l with
    | zero => exact e
    | succ l =>
      simpa only [Nat.add_assoc,Nat.add_comm 1 l] using t l (Nat.lt_of_succ_lt_succ hl)

#print axioms Law.gcd
#print axioms decode
end
end SigmaPeriod

/-! Only the difference of the two products can introduce large primes. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
lemma Law.support (g : Law c B) (pp : p.Prime)
    (h : p∣bottom c i d ∨ p∣topCoeff c i d) : p≤ B^2 := by
  induction d with
  | zero =>
    simp only [bottom,topCoeff,or_self] at h
    exact (pp.not_dvd_one h).elim
  | succ d ih =>
    obtain ⟨pos,le⟩ := g.b (i+d)
    rw [bottom,topCoeff,pp.dvd_mul,pp.dvd_mul] at h
    rcases h with (a|a)|(a|a)
    · exact ih (.inl a)
    · exact ((Nat.le_of_dvd pos a).trans le).trans (Nat.le_self_pow (by decide) B)
    · exact ih (.inr a)
    · exact (Nat.le_of_dvd (sigma_pos 1 _ pos.ne') a).trans
        ((sigma_bound _).trans (Nat.pow_le_pow_left le _))

def gap (c : ℕ → ℕ) (i d : ℕ) := topCoeff c i d-bottom c i d

lemma Law.plus (g : Law c B) (i : ℕ) (h : 0< d) :
    bottom c i d+gap c i d=topCoeff c i d :=
  Nat.add_sub_of_le (top_gt g.b g.gt i h).le

lemma Law.pos (g : Law c B) (i : ℕ) (h : 0< d) : 0< gap c i d :=
  Nat.sub_pos_of_lt (top_gt g.b g.gt i h)

lemma Law.coprime (g : Law c B) (i : ℕ) (h : 0< d) :
    (bottom c i d).Coprime (gap c i d) :=
  (Nat.coprime_sub_self_right (top_gt g.b g.gt i h).le).mpr (g.clean.both i i d d)

lemma Law.radical (g : Law c B) (i : ℕ) (h : 0< d) :
    SigmaDominant.rad (bottom c i d*gap c i d*topCoeff c i d) ∣
      (B^2).factorial*rad (gap c i d) := by
  by_cases zero : (B^2).factorial*rad (gap c i d)=0
  · rw [zero]; exact dvd_zero _
  rw [SigmaDominant.rad,←Nat.radical_eq_prod_primeFactors,Nat.radical_dvd_iff zero]
  intro p hp
  obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨pp,?_,zero⟩
  by_cases w : p∣gap c i d
  · have m := Nat.mem_primeFactors.mpr ⟨pp,w,(g.pos i h).ne'⟩
    rw [rad,Nat.radical_eq_prod_primeFactors]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ m) _
  apply dvd_mul_of_dvd_left
  apply Nat.dvd_factorial pp.pos
  apply g.support (i:=i) (d:=d) pp
  simpa only [pp.dvd_mul,w,or_false] using dv

lemma Law.abc (g : Law c B) (i : ℕ) (h : 0< d)
    (abc : SigmaDominant.PowerBound r K) :
    topCoeff c i d^r≤ K*((B^2).factorial*rad (gap c i d))^(r+1) := by
  have e := abc _ _ (g.b.prod_pos i d).1 (g.pos i h) (g.coprime i h)
  rw [g.plus i h] at e
  refine e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  have u : 0< rad (gap c i d) :=
    Nat.pos_of_dvd_of_pos UniqueFactorizationMonoid.radical_dvd_self (g.pos i h)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) u) (g.radical i h)

#print axioms Law.support
#print axioms Law.plus
#print axioms Law.pos
#print axioms Law.coprime
#print axioms Law.radical
#print axioms Law.abc
end
end SigmaPeriod

/-! The center modulo the prefix product is independent of the suffix. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
lemma prefix_dvd (c : ℕ → ℕ) (i : ℕ) (nd : n≤ d) :
    bottom c i n∣bottom c i d := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le nd
  rw [(split c i n l).1]
  exact Nat.dvd_mul_right _ _

lemma Law.residue (g : Law c B) (i : ℕ) (h : 0< d) (nd : n≤ d) :
    topCoeff c i n*bias c i d ≡ bias c i n*gap c i d [MOD bottom c i n] := by
  have r : topCoeff c i d ≡ gap c i d [MOD bottom c i n] := by
    rw [←g.plus i h]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr
      (prefix_dvd c i nd)).add_right (gap c i d)
  refine Nat.ModEq.trans ?_ (r.mul_left (bias c i n))
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le nd
  obtain ⟨_,a,b⟩ := split c i n l
  rw [a,b,mul_add,show bias c i n*(topCoeff c i n*topCoeff c (i+n) l)=
      topCoeff c i n*(topCoeff c (i+n) l*bias c i n) by ring]
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (Nat.dvd_mul_right _ _) _

lemma residue_pair (g : Law c B) (w : Law f B)
    (h : 0< d) (l : 0< m) (nd : n≤ d) (nm : n≤ m) (same : Agree c f i j n) :
    bias c i d*gap f j m ≡ bias f j m*gap c i d [MOD bottom c i n] := by
  obtain ⟨eb,et,ez⟩ := equal_prefix same
  have a := g.residue i h nd
  have b := w.residue j l nm
  rw [←eb,←et,←ez] at b
  apply Nat.ModEq.cancel_left_of_coprime (g.clean.both i i n n).gcd_eq_one
  rw [←mul_assoc,←mul_assoc]
  refine (a.mul_right _).trans (Nat.ModEq.trans ?_ (b.mul_right _).symm)
  rw [mul_right_comm]

#print axioms prefix_dvd
#print axioms Law.residue
#print axioms residue_pair
end
end SigmaPeriod

/-! A power saving for the part of the products missed by their radicals. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
lemma saving (x : 0< X) (hi : X≤ Y^r) (abc : X^r≤ K*(S*Z)^(r+1))
    (lo : Y*Z≤ B*X) : Y≤ K*(S*B)^(r+1) := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos x (r+1))
  calc
    Y*X^(r+1) = Y*X^r*X := by ring
    _ ≤ Y*X^r*Y^r := Nat.mul_le_mul_left _ hi
    _ = Y^(r+1)*X^r := by ring
    _ ≤ Y^(r+1)*(K*(S*Z)^(r+1)) := Nat.mul_le_mul_left _ abc
    _ = K*(S*(Y*Z))^(r+1) := by simp only [mul_pow]; ring
    _ ≤ K*(S*(B*X))^(r+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ lo) _)
    _ = _ := by rw [←mul_assoc S B X,mul_pow (S*B),mul_assoc]

lemma multiscale (g : Law c B) (w : Law f B) (i j : ℕ)
    (h : 0< d) (l : 0< m) (abc : SigmaDominant.PowerBound r K) :
    (topCoeff c i d*topCoeff f j m)^r ≤
      K^2*((B^2).factorial^2*(rad (gap c i d)*rad (gap f j m)))^(r+1) := by
  rw [mul_pow]
  refine (Nat.mul_le_mul (g.abc i h abc) (w.abc j l abc)).trans_eq ?_
  rw [mul_mul_mul_comm,←mul_pow,←sq,mul_mul_mul_comm,←sq]

lemma volume (g : Law c B) (w : Law f B) (i j : ℕ) (size : d+m≤ t*n) :
    topCoeff c i d*topCoeff f j m ≤ (2^n)^((B^2)^t) := by
  have p : 0< B := (g.b 0).1.trans_le (g.b 0).2
  refine (Nat.mul_le_mul (bounds g.b g.gt i d).2.1 (bounds w.b w.gt j m).2.1).trans ?_
  rw [←pow_add]
  refine (Nat.pow_le_pow_right (pow_pos p 2) size).trans ?_
  rw [pow_mul,←pow_mul 2,mul_comm n,pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

#print axioms saving
#print axioms multiscale
#print axioms volume
end
end SigmaPeriod

/-! A common prefix forces equality of the two centers for sufficiently long blocks. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
def Test (c : ℕ → ℕ) (i d : ℕ) := rad (gap c i d)∣bias c i d

lemma rad_part (c : ℕ → ℕ) (i d : ℕ) : rad (gap c i d)∣gap c i d :=
  UniqueFactorizationMonoid.radical_dvd_self

lemma crossed (g : Law c B) (w : Law f B)
    (h : 0< d) (l : 0< m) (nd : n≤ d) (nm : n≤ m) (same : Agree c f i j n)
    (u : Test c i d) (v : Test f j m)
    (lt : bias f j m*gap c i d < bias c i d*gap f j m) :
    2^n*(rad (gap c i d)*rad (gap f j m))≤ B^3*(topCoeff c i d*topCoeff f j m) := by
  have a := (Nat.modEq_iff_dvd' lt.le).mp (residue_pair g w h l nd nm same).symm
  have b := Nat.dvd_sub (Nat.mul_dvd_mul u (rad_part f j m))
    (show rad (gap c i d)*rad (gap f j m) ∣ bias f j m*gap c i d by
      rw [mul_comm (bias f j m)]
      exact Nat.mul_dvd_mul (rad_part c i d) v)
  have c1 := (g.coprime i h).of_dvd_left (prefix_dvd c i nd)
  have c2 := (w.coprime j l).of_dvd_left (prefix_dvd f j nm)
  rw [←(equal_prefix same).1] at c2
  have cop := (c1.of_dvd_right (rad_part c i d)).mul_right (c2.of_dvd_right (rad_part f j m))
  have s := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) (cop.mul_dvd_of_dvd_of_dvd a b)
  have et := bounds g.b g.gt i d
  have be : bias c i d ≤ B^3*topCoeff c i d := (Nat.le_add_right ..).trans et.2.2
  exact (Nat.mul_le_mul_right _ (bounds g.b g.gt i n).1).trans
    (s.trans ((Nat.sub_le ..).trans ((Nat.mul_le_mul be (Nat.sub_le ..)).trans_eq
      (mul_assoc ..))))

lemma limit (g : Law c B) (w : Law f B)
    (h : 0< d) (l : 0< m) (nd : n≤ d) (nm : n≤ m) (same : Agree c f i j n)
    (u : Test c i d) (v : Test f j m) (size : d+m≤ t*n)
    (abc : SigmaDominant.PowerBound ((B^2)^t) K)
    (lt : bias f j m*gap c i d < bias c i d*gap f j m) :
    2^n ≤ K^2*((B^2).factorial^2*B^3)^((B^2)^t+1) :=
  saving (Nat.mul_pos (g.b.prod_pos i d).2 (w.b.prod_pos j m).2)
    (volume g w i j size) (multiscale g w i j h l abc) (crossed g w h l nd nm same u v lt)

def SameCenter (c f : ℕ → ℕ) (i j d m : ℕ) :=
  bias c i d*gap f j m = bias f j m*gap c i d

theorem centers (B t : ℕ) : ∃ N : ℕ, ∀ {c f : ℕ → ℕ} {i j n d m : ℕ},
    Law c B → Law f B → N≤ n → n≤ d → n≤ m → d+m≤ t*n →
    Test c i d → Test f j m → Agree c f i j n → SameCenter c f i j d m := by
  by_cases hp : 0< B
  · obtain ⟨K,abc⟩ := SigmaDominant.power_bound (pow_pos (pow_pos hp 2) t)
    let M := K^2*((B^2).factorial^2*B^3)^((B^2)^t+1)
    refine ⟨M+1,?_⟩
    intro c f i j n d m g w big nd nm size u v same
    have h : 0< d := by omega
    have l : 0< m := by omega
    have less : M<2^n := lt_trans (show M< n from big) Nat.lt_two_pow_self
    apply le_antisymm
    · exact le_of_not_gt fun lt => less.not_ge (limit g w h l nd nm same u v size abc lt)
    · rw [add_comm d m] at size
      have s : Agree f c j i n := fun k hk => (same k hk).symm
      exact le_of_not_gt fun lt => less.not_ge (limit w g l h nm nd s v u size abc lt)
  · refine ⟨1,?_⟩
    intro c f i j n d m g
    exact (hp ((g.b 0).1.trans_le (g.b 0).2)).elim

#print axioms rad_part
#print axioms crossed
#print axioms limit
#print axioms centers
end
end SigmaPeriod

/-! Exact transformation law for a center under a single cyclic rotation. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
lemma turn (pos : 0< c i) (h : c (i+d)=c i) :
    bottom c (i+1) d = bottom c i d ∧
    topCoeff c (i+1) d = topCoeff c i d ∧ gap c (i+1) d = gap c i d := by
  obtain ⟨e,f,_⟩ := first c i d
  rw [bottom,h,mul_comm _ (c i)] at e
  rw [topCoeff,h,mul_comm _ (σ 1 (c i))] at f
  have e1 := (Nat.eq_of_mul_eq_mul_left pos e).symm
  have f1 := (Nat.eq_of_mul_eq_mul_left (sigma_pos 1 _ pos.ne') f).symm
  exact ⟨e1,f1,by rw [gap,gap,e1,f1]⟩

lemma Law.transform (g : Law c B) (hd : 0< d) (h : c (i+d)=c i) :
    σ 1 (c i)*bias c i d = c i*bias c (i+1) d+price (c i)*gap c i d := by
  have eq := (first c i d).2.2
  rw [bias,h,(turn (g.b i).1 h).2.1,←g.plus i hd] at eq
  nlinarith only [eq]

lemma successor (g : Law c B) (w : Law f B) (hd : 0< d) (hm : 0< m)
    (hc : c (i+d)=c i) (hf : f (j+m)=f j) (e : SameCenter c f i j d m)
    (a : c i=f j) : SameCenter c f (i+1) (j+1) d m := by
  have s := congrArg (fun x => σ 1 (c i)*x) e
  change σ 1 (c i)*(bias c i d*gap f j m)=
    σ 1 (c i)*(bias f j m*gap c i d) at s
  rw [←mul_assoc,←mul_assoc,g.transform hd hc,a,w.transform hm hf,mul_comm _ (gap c i d)] at s
  rw [SameCenter,(turn (g.b i).1 hc).2.2,(turn (w.b j).1 hf).2.2]
  apply Nat.eq_of_mul_eq_mul_left (w.b j).1
  nlinarith only [s]

#print axioms turn
#print axioms Law.transform
#print axioms successor
end
end SigmaPeriod

/-! Within a fixed alphabet the center determines every letter of a periodic word. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
def Period (c : ℕ → ℕ) (d : ℕ) := ∀ i, c (i+d)=c i

lemma Period.same (per : Period c d) (i k : ℕ) :
    c (i+k*d)=c i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,per,ih]

lemma occurs (c : ℕ → ℕ) (i : ℕ) (a : k< d) :
    c (i+k)∣bottom c i d := by
  apply dvd_trans _ (prefix_dvd c i (show k+1≤ d from a))
  rw [bottom]
  exact Nat.dvd_mul_left ..

lemma Period.constant (per : Period c d) (g : Law c B) (i : ℕ) :
    bottom c i d=bottom c 0 d := by
  induction i with
  | zero => rfl
  | succ i ih => exact (turn (g.b i).1 (per i)).1.trans ih

lemma Period.all (per : Period c d) (g : Law c B) (h : 0< d) (i k : ℕ) :
    c k∣bottom c i d := by
  rw [per.constant g i,←per.constant g k]
  exact occurs c k (k:=0) h

lemma letter (g : Law c B) (w : Law f B) (l : 0< m) (h : 0< d)
    (e : SameCenter c f i j d m) (a : c i∣bottom f j m) : c i∣f j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have div : c i∣bias f j (s+1)*gap c i (k+1) := by
    rw [←show bias c i (k+1)*gap f j (s+1)=bias f j (s+1)*gap c i (k+1) from e]
    exact dvd_mul_of_dvd_left (starts ..).2 _
  have cop := (g.coprime i h).of_dvd_left (starts c i k).1
  exact (Nat.dvd_gcd (cop.dvd_of_dvd_mul_right div) a).trans (w.gcd j s).dvd

def Alphabet (c f : ℕ → ℕ) := Set.range c=Set.range f

lemma Alphabet.dvd (w : Law f B) (l : 0< m) (per : Period f m)
    (al : Alphabet c f) (i j : ℕ) : c i∣bottom f j m := by
  have r : c i ∈ Set.range f := al ▸ Set.mem_range_self i
  obtain ⟨k,e⟩ := r
  rw [←e]
  exact per.all w l j k

theorem identical (g : Law c B) (w : Law f B) (h : 0< d) (l : 0< m)
    (p1 : Period c d) (p2 : Period f m) (al : Alphabet c f)
    (e : SameCenter c f i j d m) (k : ℕ) : c (i+k)=f (j+k) := by
  induction k generalizing i j with
  | zero =>
    exact Nat.dvd_antisymm (letter g w l h e (al.dvd w l p2 i j))
      (letter w g h l (Eq.symm e) (Alphabet.dvd g h p1 (Eq.symm al) j i))
  | succ k ih =>
    have a := Nat.dvd_antisymm (letter g w l h e (al.dvd w l p2 i j))
      (letter w g h l (Eq.symm e) (Alphabet.dvd g h p1 (Eq.symm al) j i))
    simpa only [Nat.add_assoc,add_comm 1 k] using
      ih (successor g w h l (p1 i) (p2 j) e a)

#print axioms Period.same
#print axioms occurs
#print axioms Period.constant
#print axioms Period.all
#print axioms letter
#print axioms Alphabet.dvd
#print axioms identical
end
end SigmaPeriod

/-! Long common prefixes determine both periodic words and balanced powers. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
lemma Law.test (g : Law c B) (h : 0< d) (i : ℕ) (p : Period c d) : Test c i d :=
  g.adm.period_test g.b g.clean g.gt h p i

lemma Law.high (g : Law c B) (h : 0< d) (rep : Repeat c i d ((B^2)^d)) : Test c i d := by
  by_cases z : bias c i d=0
  · rw [Test,z]; exact dvd_zero _
  refine (Nat.radical_dvd_iff z).mpr ?_
  intro p hp
  obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have le : p≤(B^2)^d := (Nat.le_of_dvd (g.pos i h) dv).trans
    ((Nat.sub_le ..).trans (bounds g.b g.gt i d).2.1)
  refine Nat.mem_primeFactors.mpr ⟨pp,g.adm.power_test g.b g.clean g.gt h pp ?_ dv,z⟩
  exact fun r er => rep r (er.trans ((Nat.sub_le p 1).trans le))

theorem powers (B t : ℕ) : ∃ N : ℕ, ∀ {c f : ℕ → ℕ} {i j n d : ℕ},
    Law c B → Law f B → 0< d → N≤ n → n≤ d → d≤ t*n →
    Repeat c i d ((B^2)^d) → Repeat f j d ((B^2)^d) →
    bottom c i d=bottom f j d → topCoeff c i d=topCoeff f j d →
    Agree c f i j n → Agree c f i j d := by
  obtain ⟨N,eq⟩ := centers B (t+t)
  refine ⟨N,?_⟩
  intro c f i j n d g w h big nd size r s eb et same
  have both := eq g w big nd nd (by rw [add_mul]; exact Nat.add_le_add size size)
    (g.high h r) (w.high h s) same
  apply decode g w eb et
  have e : gap c i d=gap f j d := by rw [gap,gap,et,eb]
  rw [SameCenter,e] at both
  exact Nat.eq_of_mul_eq_mul_right (w.pos j h) both

theorem rigidity (B t : ℕ) : ∃ N : ℕ, ∀ {c f : ℕ → ℕ} {i j n d m : ℕ},
    Law c B → Law f B → 0< d → 0< m → N≤ n → n≤ d → n≤ m → d+m≤ t*n →
    Period c d → Period f m → Alphabet c f →
    Agree c f i j n → ∀ k, c (i+k)=f (j+k) := by
  obtain ⟨N,eq⟩ := centers B t
  refine ⟨N,?_⟩
  intro c f i j n d m g w h l big nd nm size r s al same
  exact identical g w h l r s al (eq g w big nd nm size (g.test h i r) (w.test l j s) same)

lemma law_of_restrictions (r : Restrictions c B) : Law c B :=
  ⟨r.admits,r.bounded,r.gt,r.regular.clean⟩

#print axioms Law.test
#print axioms Law.high
#print axioms powers
#print axioms rigidity
#print axioms law_of_restrictions
end
end SigmaPeriod

/-! Recover the infinite word from an alphabet and an arbitrarily small fixed fraction of the period bound. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
def Short (B M : ℕ) : Set (ℕ → ℕ) :=
  {c | Law c B ∧ ∃ d, 0< d ∧ d≤ M ∧ Period c d}

lemma extend {M : ℕ} (short : c ∈ Short B M) (n : ℕ) :
    ∃ d, 0< d ∧ n≤ d ∧ d≤ n+M ∧ Period c d := by
  obtain ⟨_,d,h,le,per⟩ := short
  refine ⟨(n/d+1)*d,by positivity,?_,?_,fun i => per.same i _⟩
  · rw [Nat.add_mul,one_mul,Nat.mul_comm (n/d)]
    have s := Nat.mod_add_div n d
    have z := Nat.mod_lt n h
    omega
  · rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) le

theorem recognize (B t : ℕ) : ∃ N : ℕ, ∀ {c f : ℕ → ℕ} {i j n M : ℕ},
    c∈Short B M → f∈Short B M → N≤ n → M≤ t*n → Alphabet c f →
    Agree c f i j n → ∀ k, c (i+k)=f (j+k) := by
  obtain ⟨N,eq⟩ := rigidity B (1+t+(1+t))
  refine ⟨N,?_⟩
  intro c f i j n M g w big size al same
  obtain ⟨d,h,nd,ld,r⟩ := extend g n
  obtain ⟨m,l,nm,lm,s⟩ := extend w n
  refine eq g.1 w.1 h l big nd nm ?_ r s al same
  rw [add_mul,add_mul,one_mul]
  omega

def Minimal (c : ℕ → ℕ) (d : ℕ) :=
  Period c d ∧ 0< d ∧ ∀ k, 0< k → Period c k → d≤ k

lemma Minimal.close (g : Minimal c d) (ij : i< j) (lt : j< d)
    (same : ∀ k,c (i+k)=c (j+k)) : False := by
  obtain ⟨p,h,small⟩ := g
  have r : Period c (j-i) := by
    intro k
    rw [←p (k+(j-i)),←p k]
    have u := same (k+d-i)
    rw [show i+(k+d-i)=k+d by omega, show j+(k+d-i)=k+(j-i)+d by omega] at u
    exact u.symm
  have := small (j-i) (by omega) r
  omega

theorem rotations (B t : ℕ) : ∃ N : ℕ, ∀ {c : ℕ → ℕ} {i j n d : ℕ},
    Law c B → Minimal c d → N≤ n → d≤ t*n → i< d → j< d → Match c i j n → i=j := by
  obtain ⟨N,eq⟩ := recognize B t
  refine ⟨N,?_⟩
  intro c i j n d g mini big size li lj same
  have sh : c∈Short B d := ⟨g,d,mini.2.1,le_rfl,mini.1⟩
  have e := eq sh sh big size (show Alphabet c c from rfl) (i:=i) (j:=j) same
  rcases lt_trichotomy i j with u|u|u
  · exact (mini.close u lj e).elim
  · exact u
  · exact (mini.close u li fun k => (e k).symm).elim

#print axioms extend
#print axioms recognize
#print axioms Minimal.close
#print axioms rotations
end
end SigmaPeriod

/-! Encode all short periodic words by an alphabet and a prefix. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
abbrev Code (B n : ℕ) := Set (Fin (B+1)) × (Fin n → Fin (B+1))

def encode (B n : ℕ) (c : ℕ → ℕ) : Code B n :=
  ({k | (k : ℕ)∈Set.range c}, fun i => ⟨c i%(B+1),Nat.mod_lt _ (by omega)⟩)

lemma range_incl (b : Bounded c B) (s : (encode B n c).1=(encode B n f).1) :
    Set.range c ⊆ Set.range f := by
  rintro _ ⟨i,rfl⟩
  let v : Fin (B+1) := ⟨c i,Nat.lt_succ_of_le (b i).2⟩
  have e : v ∈ (encode B n c).1 := Set.mem_range_self i
  rw [s] at e
  exact e

lemma parse (b : Bounded c B) (a : Bounded f B)
    (e : encode B n c=encode B n f) : Alphabet c f ∧ Agree c f 0 0 n := by
  have s := congrArg Prod.fst e
  refine ⟨Set.Subset.antisymm (range_incl b s) (range_incl a s.symm),?_⟩
  intro k hk
  have m := congrArg Fin.val (congrFun (congrArg Prod.snd e) ⟨k,hk⟩)
  change c k%(B+1)=f k%(B+1) at m
  rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (b k).2),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (a k).2),←Nat.zero_add k] at m

theorem census (B t : ℕ) : ∃ N : ℕ, ∀ {M n : ℕ}, N≤ n → M≤ t*n →
    (Short B M).Finite ∧ (Short B M).ncard ≤ 2^(B+1)*(B+1)^n := by
  obtain ⟨N,eq⟩ := recognize B t
  refine ⟨N,?_⟩
  intro M n big size
  have inj : Set.InjOn (encode B n) (Short B M) := by
    intro c g f w e
    have r := parse g.1.b w.1.b e
    funext k
    simpa only [Nat.zero_add] using eq g w big size r.1 r.2 k
  have map : Set.MapsTo (encode B n) (Short B M) Set.univ := fun _ _ => Set.mem_univ _
  refine ⟨Set.Finite.of_injOn map inj (Set.finite_univ),?_⟩
  refine (Set.ncard_le_ncard_of_injOn _ (fun _ h => map h) inj).trans_eq ?_
  rw [Set.ncard_univ,Nat.card_eq_fintype_card]
  simp only [Code,Fintype.card_prod,Fintype.card_set,Fintype.card_fun,Fintype.card_fin]

#print axioms range_incl
#print axioms parse
#print axioms census
end
end SigmaPeriod

/-! The total number of allowable periodic words has subexponential growth. -/

namespace SigmaPeriod
noncomputable section
open Finset SigmaExtension ArithmeticFunction
open scoped ArithmeticFunction.sigma Classical

variable {B n m d l p a b r t i j k X Y A D E F Z K S : ℕ}
variable {c f : ℕ → ℕ}
lemma binary (h : 0< n) (v : 2*(B+1)*r*n≤ m) :
    (2^(B+1)*(B+1)^n)^r≤2^m := by
  have s := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=B+1)).le n
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_self_pow h.ne' (2^(B+1))) s) r).trans ?_
  rw [←sq,←pow_mul,←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans (le_of_eq ?_) v
  ring

theorem subexponential (B r : ℕ) (p : 0< r) : ∃ M₀ : ℕ, ∀ M≥ M₀,
    (Short B M).Finite ∧ (Short B M).ncard^r ≤ 2^M := by
  let t := 2*(B+1)*r
  have tp : 0< t := by unfold t; positivity
  obtain ⟨N,f⟩ := census B (t+t)
  refine ⟨(N+1)*t,?_⟩
  intro M h
  let n := M/t
  have big : N+1≤ n := (Nat.le_div_iff_mul_le tp).mpr h
  have size : M≤(t+t)*n := by
    have rem := Nat.mod_lt M tp
    have eq : M%t+t*n=M := Nat.mod_add_div M t
    have tt : t≤ t*n := (Nat.mul_one t).symm.le.trans
      (Nat.mul_le_mul_left t (show 1≤ n by omega))
    rw [add_mul]
    omega
  obtain ⟨fin,le⟩ := f (by omega : N≤ n) size
  exact ⟨fin,(Nat.pow_le_pow_left le r).trans
    (binary (by omega) ((Nat.mul_comm t n).le.trans (Nat.div_mul_le_self _ _)))⟩

#print axioms binary
#print axioms subexponential
end
end SigmaPeriod
