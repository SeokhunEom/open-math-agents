import SigmaLoftAll

/-! Sufficiently long quartic paths have positive leading coefficient and square order on a suffix. -/

/- The simultaneous orders of all three nonconstant coefficients persist along the suffix. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}

theorem step (w : Path X K) (e : i< K) (r : Ready p k (X i)) : Ready p k (X (i+1)) := by
  rcases le_or_gt (ord (C (X (i+1)))) (ord (C (X i))) with down|up
  · exact SigmaLoft.fall w e r down
  obtain ⟨⟨_,_,_,u⟩,_⟩ := record (X i).site (X (i+1)).site (w i e)
  obtain ⟨v,_,lv⟩ := r
  have l := v.trans up.le
  have q := u.rise up
  have a := total (p:=p) (X i).site
  have d := total (p:=p) (X (i+1)).site
  unfold C at *
  refine ⟨l,by omega,?_⟩
  by_cases k₀ : k=0
  · exact .of_le (by omega)
  have m : Deep p k (linear (X (i+1)).site*((X (i+1)).site.q:ℤ)^2) := by
    rw [SigmaLoft.first _ _ (w i e)]
    exact ((lv.right _).add (((Deep.of_le v).left _).right _)).sub
      ((((Deep.of_le l).left _).right _).right _)
  exact m.cancel (by rw [order_pow u.value 2,u.unit (by omega)];omega) (pow_ne_zero 2 u.value)

theorem keep (w : Path X K) (r : Ready p k (X i)) (a : i≤ j) (b : j≤ K) :
    Ready p k (X j) := by
  induction j,a using Nat.le_induction with
  | base => exact r
  | succ j _ ih => exact step w (by omega) (ih (by omega))

#print axioms step
#print axioms keep
end
end SigmaRedpoll

/- Remove precisely the prime-power allowance from a nonzero slope. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}

def common (d B : ℤ) : ℤ := (d.natAbs / Nat.gcd d.natAbs B.natAbs : ℕ)

omit [Fact p.Prime] in
lemma size (v : 0< B) : |d| ≤ common d B * B := by
  have a := Nat.div_mul_cancel (Nat.gcd_dvd_left d.natAbs B.natAbs)
  have b : d.natAbs ≤ d.natAbs / Nat.gcd d.natAbs B.natAbs * B.natAbs :=
    a.ge.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Int.natAbs_pos.mpr v.ne')
      (Nat.gcd_dvd_right ..)))
  have j : (d.natAbs:ℤ) ≤ common d B * (B.natAbs:ℤ) := by
    unfold common
    exact_mod_cast b
  rwa [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos v] at j

omit [Fact p.Prime] in
lemma positive (u : d≠0) (v : 0< B) : 0 < common d B :=
  pos_of_mul_pos_left ((abs_pos.mpr u).trans_le (size (d:=d) v)) v.le

lemma order (u : d≠0) (v : 0< B) : ord (common d B) = ord d - ord B := by
  have hp := (Fact.out : Nat.Prime p)
  change padicValNat p (common d B).natAbs =
    padicValNat p d.natAbs - padicValNat p B.natAbs
  rw [common,Int.natAbs_natCast,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,
    ←Nat.factorization_def _ hp,Nat.factorization_div (Nat.gcd_dvd_left ..),
    Nat.factorization_gcd (Int.natAbs_ne_zero.mpr u) (Int.natAbs_ne_zero.mpr v.ne'),
    Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

#print axioms common
#print axioms size
#print axioms positive
#print axioms order
end
end SigmaRedpoll

/- A single divisor works on all later rows, including those at which an individual slope valuation rises. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}

def reserve (q : Ticket X i B) := (q.A*q.E*q.D)^5

def scale (q : Ticket X i B) := common (C (X (i+1))) (reserve q)

omit [Fact p.Prime] in
lemma reserve_pos (q : Ticket X i B) : 0< reserve q :=
  pow_pos (mul_pos (mul_pos q.pa q.pe) q.pd) _

omit [Fact p.Prime] in
lemma scale_pos (q : Ticket X i B) : 0< scale q :=
  positive (X _).site.nz (reserve_pos q)

lemma prepared (w : Path X K) (q : Ticket X i B) (l : i< K) :
    Ready p (ord (scale q)) (X i) := by
  obtain ⟨⟨_,v⟩,_⟩ := SigmaGannet.edge w l
  obtain ⟨_,c,b,s⟩ := SigmaLoft.initial (p:=p) v (height (X i).site)
    q.eq q.pa q.pe q.pd (q.pr p) rfl
  rw [scale,order v.right (reserve_pos q),reserve,order_pow (mul_pos (mul_pos q.pa q.pe) q.pd).ne']
  exact ⟨c,b,s⟩

structure Splits (G : ℤ) (x : Point L t) : Prop where
  base : G∣C x
  high : G^2∣h x.site
  middle : G∣linear x.site

omit [Fact p.Prime] in
theorem divides (w : Path X K) (q : Ticket X i B) (l : i< K) (u : i≤ j) (z : j≤ K) :
    Splits (scale q) (X j) := by
  have a (r : ℕ) [Fact r.Prime] := keep w (prepared (p:=r) w q l) u z
  have g := (scale_pos q).ne'
  refine ⟨SigmaGannet.from_primes g (fun r _ => Deep.of_le (a r).1),
    SigmaGannet.from_primes (pow_ne_zero 2 g) ?_,SigmaGannet.from_primes g (fun r _ => (a r).2.2)⟩
  intro r hr
  rw [order_pow g]
  exact Deep.of_le (a r).2.1

#print axioms reserve
#print axioms scale
#print axioms reserve_pos
#print axioms scale_pos
#print axioms prepared
#print axioms Splits.base
#print axioms divides
end
end SigmaRedpoll

/- Bound the leading coefficient after removing the common scale in terms of the first ticket. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}

def price (B : ℤ) := 260*5^20*B^104

omit [Fact p.Prime] in
lemma price_pos (q : Ticket X i B) : 0< price B := by
  have u := q.pa.trans_le q.boundA
  unfold price
  positivity

omit [Fact p.Prime] in
lemma price_bound (q : Ticket X i B) :
    (64*(2*B^2)+2)*(2*B^2)*(reserve q)^4 ≤ price B := by
  have a := q.pa
  have b := q.pe
  have d := q.pd
  have l := a.trans_le q.boundA
  have t : 64*(2*B^2)+2 ≤ 130*B^2 := by nlinarith
  have m : q.A*q.E*q.D ≤ B*B*(5*B^3) := by
    gcongr
    · exact q.boundA
    · exact q.boundE
    · exact q.boundD
  unfold reserve
  calc
    _ ≤ 130*B^2*(2*B^2)*((B*B*(5*B^3))^5)^4 := by gcongr
    _ = price B := by unfold price;ring

omit [Fact p.Prime] in
theorem cheap (w : Path X K) (q : Ticket X i B) (l : i+2≤ K) :
    |L| ≤ price B * scale q^4 := by
  have j := q.boundC
  have f : |L| ≤ (64*(2*B^2)+2)*(2*B^2)*C (X (i+1))^4 := by
    apply (SigmaLoft.size w l).trans
    have v : 64*C (X i)^2+2*C (X (i+1))^2 ≤ (64*(2*B^2)+2)*C (X (i+1))^2 := by
      linarith
    convert mul_le_mul v j (sq_nonneg _) (by positivity) using 1
    ring
  have g : |C (X (i+1))| ≤ scale q*reserve q := size (reserve_pos q)
  have r := pow_le_pow_left₀ (abs_nonneg _) g 4
  rw [Even.pow_abs (by decide : Even 4),mul_pow] at r
  apply f.trans
  calc
    _ ≤ (64*(2*B^2)+2)*(2*B^2)*(scale q^4*reserve q^4) :=
      mul_le_mul_of_nonneg_left r (by positivity)
    _ = (64*(2*B^2)+2)*(2*B^2)*reserve q^4*scale q^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (price_bound q) (by positivity)

#print axioms price
#print axioms price_pos
#print axioms price_bound
#print axioms cheap
end
end SigmaRedpoll

/- The contact identities are homogeneous in the change of coordinates at the sample. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}

omit [Fact p.Prime] in
lemma descend (g : G≠0) (w : Contact (G*c) (G*d) (G^2*b) (G*s) x y a z u v) :
    ∃ Z U V : ℤ,Contact c d b s x y a Z U V := by
  let Z := d*x-c*y
  let U := Z^2+Z*d+d^2
  let V := b*y^2-s*y*d+(a+1)*d^2
  have e : z=G*Z := by rw [w.diff];unfold Z;ring
  have i : u=G^2*U := by rw [w.norm,e];unfold U;ring
  have j : v=G^2*V := by rw [w.cofactor];unfold V;ring
  have y₀ := w.sign
  have l : Int.gcd d y=1 := by
    apply Nat.dvd_one.mp
    rw [←y₀]
    exact Int.dvd_gcd ((Int.gcd_dvd_left d y).trans (dvd_mul_left _ _)) (Int.gcd_dvd_right d y)
  refine ⟨Z,U,V,right_ne_zero_of_mul w.left,right_ne_zero_of_mul w.right,
    right_ne_zero_of_mul w.quad,w.value,l,rfl,rfl,rfl,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 4 g)
    have t := w.product
    rw [i,j] at t
    linear_combination t
  apply mul_left_cancel₀ (pow_ne_zero 4 g)
  have t := w.slope
  rw [i,j,e] at t
  linear_combination t

#print axioms descend
end
end SigmaRedpoll

/- All contacts in the suffix share an integral leading coefficient whose absolute value is bounded by the ticket price. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}

omit [Fact p.Prime] in
lemma quotient (v : Splits G (X i)) : G^4∣L := by
  obtain ⟨b,j⟩ := v.high
  obtain ⟨c,k⟩ := v.base
  have r : h (X i).site*C (X i)^2=L := height (X i).site
  rw [j,k] at r
  refine ⟨b*c^2,?_⟩
  linear_combination -r

omit [Fact p.Prime] in
lemma normalized (w : Path X K) (e : j< K) (g : G≠0) (m : L=G^4*M)
    (v : Splits G (X j)) (f : Splits G (X (j+1))) :
    ∃ c d b s z u r : ℤ,
      Contact c d b s (X j).site.q (X (j+1)).site.q (X j).site.a z u r ∧
      b*c^2=M ∧ d^2∣M := by
  obtain ⟨c,a⟩ := v.base
  obtain ⟨b,y⟩ := v.high
  obtain ⟨s,l⟩ := v.middle
  obtain ⟨d,p⟩ := f.base
  obtain ⟨t,q⟩ := f.high
  obtain ⟨⟨r,k⟩,_⟩ := SigmaGannet.edge w e
  rw [a,p,y,l] at k
  obtain ⟨z,u,h₀,w₀⟩ := descend g k
  refine ⟨c,d,b,s,z,u,h₀,w₀,?_,?_⟩
  · have h' : h (X j).site*C (X j)^2=L := height (X j).site
    rw [y,a,m] at h'
    apply mul_left_cancel₀ (pow_ne_zero 4 g)
    linear_combination h'
  refine ⟨t,?_⟩
  have h' : h (X (j+1)).site*C (X (j+1))^2=L := height (X (j+1)).site
  rw [q,p,m] at h'
  apply mul_left_cancel₀ (pow_ne_zero 4 g)
  linear_combination -h'

def Charts (X : ℕ → Point L t) (i K : ℕ) (M : ℤ) :=
  ∀ j,i≤ j → j< K → ∃ c d b s z u r : ℤ,
      Contact c d b s (X j).site.q (X (j+1)).site.q (X j).site.a z u r ∧
      b*c^2=M ∧ d^2∣M

omit [Fact p.Prime] in
theorem charts (w : Path X K) (q : Ticket X i B) (l : i+2≤ K) :
    ∃ G M : ℤ,0< G ∧ L=G^4*M ∧ |M| ≤ price B ∧ Charts X i K M := by
  have h₀ := scale_pos q
  have v (j : ℕ) := divides (j:=j) w q (by omega)
  obtain ⟨M,b⟩ := quotient (v i le_rfl (by omega))
  refine ⟨_,_,h₀,b,?_,fun j a z =>
    normalized w z h₀.ne' b (v j a z.le) (v (j+1) (by omega) (by omega))⟩
  have t := (congrArg abs b).symm.le.trans (cheap w q l)
  rw [abs_mul,abs_of_pos (pow_pos h₀ _),mul_comm (price B)] at t
  exact le_of_mul_le_mul_left t (pow_pos h₀ _)

#print axioms quotient
#print axioms normalized
#print axioms Charts
#print axioms charts
end
end SigmaRedpoll

/- Dropping one stride squares the suffix cost when it is read backwards above the fixed threshold. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

theorem backwards (w : Path X (n+1)) (e : stride≤ n)
    (h₀ : factor^2 ≤ cost (segment X stride) (n-stride)) :
    cost (segment X stride) (n-stride)^2 ≤ cost X n := by
  obtain ⟨i,u,v⟩ := SigmaLoft.block X 114240 (by decide) e
  have f : 5*i+5 ≤ stride := by unfold stride;omega
  have l := translate w (i:=5*i) (k:=n-5*i+1) (by omega)
  have s := SigmaLoft.tail l (by omega)
  rw [dates] at s
  have z := later_part (segment X (5*i+5)) (i:=stride-(5*i+5)) (j:=n-stride)
    (n:=n-5*i-5) (by omega)
  rw [dates,Nat.add_sub_of_le f] at z
  have y := Nat.pow_le_pow_left (z.trans s) 2
  rw [mul_pow,←pow_mul,show 28560*2=(57120:ℕ) by decide,pow_two] at y
  have p := y.trans (Nat.mul_le_mul_right _ h₀)
  have a := le_of_mul_le_mul_left p (cost_pos ..)
  have b := Nat.pow_le_pow_left a 2
  rw [←pow_mul,show 57120*2=(114240:ℕ) by decide] at b
  exact b.trans v

theorem backwards_iter (w : Path X (n+1)) (e : stride*k≤ n)
    (h₀ : factor^2 ≤ cost (segment X (stride*k)) (n-stride*k)) :
    cost (segment X (stride*k)) (n-stride*k)^(2^k) ≤ cost X n := by
  induction k generalizing n X with
  | zero =>
    have a : segment X 0=X := by funext i;simp [SigmaKittiwake.segment]
    simp only [Nat.mul_zero,a,Nat.sub_zero,pow_zero,pow_one,le_refl]
  | succ k ih =>
    have a : stride*(k+1)=stride+stride*k := by ring
    rw [a] at e h₀ ⊢
    have z : stride≤ n := by omega
    have t := later_part (segment X stride) (i:=stride*k) (j:=n-(stride+stride*k))
      (n:=n-stride) (by omega)
    rw [dates] at t
    have v := backwards w z (h₀.trans t)
    have b := translate w (i:=stride) (k:=n-stride+1) (by omega)
    have u : factor^2 ≤ cost (segment (segment X stride) (stride*k)) (n-stride-stride*k) := by
      rw [dates,Nat.sub_sub];exact h₀
    have f := ih b (by omega) u
    rw [dates,Nat.sub_sub] at f
    rw [pow_succ,pow_mul]
    exact (Nat.pow_le_pow_left f 2).trans v

#print axioms backwards
#print axioms backwards_iter
end
end SigmaRedpoll

/- When the suffix is long, a ticket chosen there bounds the reduced leading coefficient by a fixed small power of the suffix cost. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

lemma price_power (d : ℤ) : price (scaleCap d) = price (scaleCap 1)*d^24960 := by
  rw [SigmaLoft.cap_power]
  unfold price
  rw [mul_pow,←pow_mul,←mul_assoc]

lemma price_one : 0< price (scaleCap 1) := by
  have t : 0< scaleCap 1 := SigmaLoft.cap_one
  unfold price
  positivity

def threshold := max (factor^2) (1000 * (price (scaleCap 1)).toNat)

def margin := max 5 (SigmaLoft.overhead threshold)


lemma cutoff_aux {y : ℕ} (w : Path X (n+1)) (u : max 5 (SigmaLoft.overhead y)≤ n) :
    y< cost X n := by
  by_contra! h
  exact (SigmaLoft.bounded w h).not_ge (le_of_max_le_right u)

lemma sufficient (w : Path X (n+1)) (u : margin ≤ n) : threshold< cost X n :=
  cutoff_aux (y:=threshold) w u

lemma small_aux (a : 0< d) (h₀ : d ≤ (n:ℤ)) (z : 0 ≤ M)
    (j : 1000*M.toNat ≤ n) :
    1000 * (M*d^24960) ≤ (n:ℤ)^24961 := by
  have f : 1000 * (M.toNat:ℤ) ≤ (n:ℤ) := by exact_mod_cast j
  rw [Int.toNat_of_nonneg z] at f
  rw [←mul_assoc,show (24961:ℕ)=24960+1 by decide,pow_succ (n:ℤ) 24960,mul_comm (1000*M)]
  exact mul_le_mul (pow_le_pow_left₀ a.le h₀ _) f
    (mul_nonneg (by decide) z) (by positivity)

lemma small (w : Path X (n+1)) (u : margin ≤ n) (a : 0< d) (h₀ : d≤(cost X n:ℤ)) :
    1000 * price (scaleCap d) ≤ (cost X n:ℤ)^24961 := by
  rw [price_power]
  exact small_aux a h₀ price_one.le (le_of_max_le_right (sufficient w u).le)

#print axioms price_power
#print axioms price_one
#print axioms threshold
#print axioms margin
#print axioms cutoff_aux
#print axioms sufficient
#print axioms small_aux
#print axioms small
end
end SigmaRedpoll

/- The first seven points control a common fourth power divisor on the remaining path. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

lemma room (u : margin ≤ n) : 5≤ n := le_of_max_le_left u

lemma local_scale (w : Path X (n+1)) (e : margin≤ n) :
    ∃ G M : ℤ, 0< G ∧ L=G^4*M ∧ 1000* |M| ≤ (cost X n:ℤ)^24961 ∧ Charts X 4 (n+1) M := by
  have l := room e
  have y : Path X 6 := fun j v => w j (by omega)
  obtain ⟨i,_,j,⟨q⟩⟩ := SigmaLoft.seven y
  obtain ⟨G,M,g,h,v,d⟩ := charts w q (by omega)
  have z : (0:ℤ) < cost X 5 := by exact_mod_cast cost_pos X 5
  have a : (cost X 5:ℤ) ≤ cost X n := by exact_mod_cast first_part X l
  exact ⟨G,M,g,h,(Int.mul_le_mul_of_nonneg_left v (by decide)).trans (small w e z a),
    fun k r => d k (j.trans r)⟩

#print axioms room
#print axioms local_scale
end
end SigmaRedpoll

/- A fixed number of initial strides per bit suffices to make the remaining coefficient small. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

lemma relocate (h : Charts (segment X i) 4 (n-i+1) M) : Charts X (i+4) (n+1) M := by
  rintro j l u
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  exact h b (by omega) (by omega)

lemma through {m : ℕ} (g : 0< m) (h : 1000* |M| ≤ (m:ℤ)^24961)
    (b : m^(2^(k+15)) ≤ L.natAbs) : (1000* |M|)^(2^k) ≤ |L| := by
  have t := pow_le_pow_left₀ (by positivity) h (2^k)
  have a : 24961*2^k ≤ 2^(k+15) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  rw [←pow_mul] at t
  have l : (1:ℤ)≤ m := by exact_mod_cast g
  apply (t.trans (pow_le_pow_right₀ l a)).trans
  rw [←Int.natCast_natAbs]
  exact_mod_cast b

def skip (k : ℕ) := stride*(k+15)

theorem suffix (w : Path X (n+1)) (e : skip k + margin ≤ n) :
    ∃ G M : ℤ, 0< G ∧ L=G^4*M ∧ (1000* |M|)^(2^k) ≤ |L| ∧
      Charts X (skip k+4) (n+1) M := by
  have f := (Nat.le_add_right ..).trans e
  have h := translate w (i:=skip k) (k:=n-skip k+1) (by omega)
  have u : margin ≤ n-skip k := Nat.le_sub_of_add_le' e
  obtain ⟨G,M,a,l,d,c⟩ := local_scale h u
  have p : factor^2 ≤ cost (segment X (skip k)) (n-skip k) :=
    le_of_max_le_left (sufficient h u).le
  have z := backwards_iter (k:=k+15) w f p
  exact ⟨G,M,a,l,through (cost_pos ..) d (z.trans (SigmaLoft.spend w)),relocate c⟩

#print axioms relocate
#print axioms through
#print axioms skip
#print axioms suffix
end
end SigmaRedpoll

/- The contact gives a simultaneous affine and quadratic approximation with a common bound. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

structure Bounds (M c d b : ℤ) : Prop where
  nz : M≠0
  quad : |b|≤|M|
  first : c^2≤|M|
  last : d^2≤|M|

lemma div_bound (g : M≠0) (h : c∣M) : |c|≤|M| :=
  Int.le_of_dvd (abs_pos.mpr g) ((abs_dvd_abs _ _).mpr h)

lemma bounds (w : Contact c d b s x y a z u v) (q : b*c^2=M) (e : d^2∣M) :
    Bounds M c d b := by
  have h : M≠0 := by rw [←q]; exact mul_ne_zero w.quad (pow_ne_zero 2 w.left)
  refine ⟨h,div_bound h ⟨_,q.symm⟩,?_,?_⟩
  · exact Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr (q ▸ dvd_mul_left ..))
  · exact Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr e)

lemma approx (w : Contact c d b s x y a z u v) (h : Bounds M c d b) (e : 0< y) :
    |d*x-c*y|≤2* |M| ∧ |a*d^2-b*y^2|≤5* |M| * y := by
  have p := w.bounds
  refine ⟨by rw [←w.diff];linarith only [p.2.2,h.last],?_⟩
  have f : |v-d^2|≤|M| := by
    rw [abs_le];constructor <;> linarith only [p.1,p.2.1,h.last]
  have j : |d*s-2*b*y| ≤ 4* |M| :=
    w.derivative.trans (by nlinarith only [h.first,h.last,sq_abs c,sq_abs d,sq_nonneg (|c|-|d|)])
  rw [show a*d^2-b*y^2=(v-d^2)+(d*s-2*b*y)*y by rw [w.cofactor];ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos e]
  have i := mul_le_mul_of_nonneg_right j e.le
  nlinarith only [f,i,mul_le_mul_of_nonneg_left (show 1≤ y from e) (abs_nonneg M)]

#print axioms Bounds
#print axioms div_bound
#print axioms bounds
#print axioms approx
end
end SigmaRedpoll

/- A negative common leading coefficient cannot occur beyond a fixed length. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

lemma sample (P : Point L t) (l : (1000* |M|)^(2^(k+1)) ≤ |L|) :
    (1000* |M|)^(2^k) < (P.site.q:ℤ) := by
  rw [pow_succ,pow_mul] at l
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (l.trans_lt P.safe.2.2.2)

lemma stretch (P : Point L t) (e : M≠0) (l : (1000* |M|)^(2^(k+1)) ≤ |L|) :
    1000* |M| < (P.site.q:ℤ) := by
  have p : 1≤1000* |M| := by have := abs_pos.mpr e;omega
  exact (le_self_pow₀ p (by positivity : (2:ℕ)^k≠0)).trans_lt (sample P l)

lemma cofactor_pos (w : Contact c d b s x y a z u v) (q : b*c^2=M) (e : d^2∣M)
    (h : 0≤ a) (l : 1000* |M|< y) : 0< b ∧ 0< M := by
  have f : 0< y := by linarith [abs_nonneg M]
  have i := (approx w (bounds w q e) f).2
  have j : 5* |M| * y < y^2 := by nlinarith only [f,l,abs_nonneg M]
  have a : 0< b := by
    by_contra! p
    have g : b≤-1 := by have := w.quad;omega
    nlinarith only [(abs_le.mp i).2,j,mul_le_mul_of_nonneg_right g (sq_nonneg y),
      mul_nonneg h (sq_nonneg d)]
  exact ⟨a,q ▸ mul_pos a (sq_pos_of_ne_zero w.left)⟩

theorem sign (w : Path X (n+1)) (h : skip (k+1)+margin ≤ n) : 0< L := by
  obtain ⟨G,M,p,r,b,t⟩ := suffix w h
  have l : 5≤ margin := le_max_left ..
  obtain ⟨c,d,f,s,z,u,v,a,q,e⟩ := t _ le_rfl (by omega)
  have y := stretch (X (skip (k+1)+4+1)) (bounds a q e).nz b
  rw [r]
  exact mul_pos (pow_pos p 4) (cofactor_pos a q e (Int.natCast_nonneg _) y).2

theorem negative (w : Path X K) (e : L<0) : K≤ skip (0+1)+margin := by
  cases K with
  | zero => exact Nat.zero_le _
  | succ n =>
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h => e.not_ge (sign (k:=0) w h).le)

#print axioms sample
#print axioms stretch
#print axioms cofactor_pos
#print axioms sign
#print axioms negative
end
end SigmaRedpoll

/- After the common rescaling the two affine coordinates have the same orientation and controlled size. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

lemma linear_bounds (h : Bounds M c d b) (i : 0< M) :
    |c|≤ M ∧ |d|≤ M ∧ |b|≤ M := by
  have a := h.first
  have t := h.last
  have z := h.quad
  rw [abs_of_pos i] at a t z
  exact ⟨by rw [abs_le]; constructor <;> nlinarith [Int.le_self_sq c,Int.le_self_sq (-c)],
    by rw [abs_le]; constructor <;> nlinarith [Int.le_self_sq d,Int.le_self_sq (-d)],z⟩

lemma affine (w : Contact c d b s x y a z u v) (h : Bounds M c d b) (i : 0< M)
    (x₀ : 1000*M< x) (y₀ : 1000*M< y) :
    0< c*d ∧ y≤3*M*x ∧ |d*x+c*y|≤4*M*x := by
  have xp : 1≤ x := by omega
  have yp : 1≤ y := by omega
  have e := (approx w h yp).1
  rw [abs_of_pos i] at e
  have p : |d*x| ≤ M*x := by
    rw [abs_mul,abs_of_pos (show 0< x from xp)]
    exact mul_le_mul_of_nonneg_right (linear_bounds h i).2.1 (by omega)
  have g : |c*y| ≤ 3*M*x := by
    rw [show c*y=d*x-(d*x-c*y) by ring]
    apply (abs_sub ..).trans
    nlinarith only [e,p,i,xp]
  have j : y ≤ |c*y| := by
    rw [abs_mul,abs_of_pos (show 0< y from yp)]
    exact le_mul_of_one_le_left (by omega) (show 1≤|c| from abs_pos.mpr w.left)
  have t : 0< c*d := by
    rcases lt_or_gt_of_ne w.left with u|u <;> rcases lt_or_gt_of_ne w.right with l|l
    · exact mul_pos_of_neg_of_neg u l
    · have m : c≤-1 := by omega
      have n : 1≤ d := l
      nlinarith only [(abs_le.mp e).2,mul_le_mul_of_nonneg_right m (show 0≤ y by omega),
        mul_le_mul_of_nonneg_right n (show 0≤ x by omega),x₀,yp,i]
    · have m : d≤-1 := by omega
      have n : 1≤ c := u
      nlinarith only [(abs_le.mp e).1,mul_le_mul_of_nonneg_right m (show 0≤ x by omega),
        mul_le_mul_of_nonneg_right n (show 0≤ y by omega),x₀,yp,i]
    · exact mul_pos u l
  exact ⟨t,j.trans g,(abs_add_le ..).trans (by linarith only [g,p])⟩

#print axioms linear_bounds
#print axioms affine
end
end SigmaRedpoll

/- A single sample satisfies a quadratic approximation whose error is linear in the sample. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

lemma diagonal (w : Contact c d b s x y a z u v) (h : Bounds M c d b) (i : 0< M)
    (x₀ : 1000*M< x) (y₀ : 1000*M< y) :
    |a*c^2-b*x^2|≤23*M^3*x := by
  have xp : 0< x := by omega
  have yp : 0< y := by omega
  obtain ⟨t,r⟩ := approx w h yp
  have f := h.first
  rw [abs_of_pos i] at t r f
  obtain ⟨_,l,g⟩ := affine w h i x₀ y₀
  have j : |(a*d^2-b*y^2)*c^2|≤15*M^3*x := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg c)]
    calc
      _ ≤ (5*M*(3*M*x))*M := mul_le_mul
        (r.trans (mul_le_mul_of_nonneg_left l (by positivity))) f (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have p : |b*(d*x-c*y)*(d*x+c*y)| ≤ 8*M^3*x := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ M*(2*M)*(4*M*x) := mul_le_mul
        (mul_le_mul (linear_bounds h i).2.2 t (abs_nonneg _) i.le) g
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  apply le_trans (le_mul_of_one_le_right (abs_nonneg _)
    (show 1≤ d^2 from sq_pos_of_ne_zero w.right))
  rw [←abs_of_nonneg (sq_nonneg d),←abs_mul,
    show (a*c^2-b*x^2)*d^2=(a*d^2-b*y^2)*c^2-b*(d*x-c*y)*(d*x+c*y) by ring]
  exact (abs_sub ..).trans (by linarith only [j,p])

#print axioms diagonal
end
end SigmaRedpoll

/- Inside the long suffix both ratios between the cofactor and the square are bounded by twice the reduced coefficient. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

lemma ample (h : 0< M) (u : (1000*M)^4 < x) :
    1000*M< x ∧ 46*M^3< x := by
  have m : 1≤ M := h
  have y : M^1 ≤ M^3 := pow_le_pow_right₀ m (by decide)
  have l : M^3 ≤ M^4 := pow_le_pow_right₀ m (by decide)
  rw [mul_pow] at u
  constructor <;> nlinarith only [u,y,l,pow_pos h 4]

lemma ratio (w : Contact c d b s x y a z u v) (h : Bounds M c d b) (i : 0< M)
    (j : 0< b) (p : 0≤ a) (x₀ : (1000*M)^4< x) (y₀ : 1000*M< y) :
    a≤2*M*x^2 ∧ x^2≤2*M*a := by
  have ⟨f,l⟩ := ample i x₀
  have xp : 0< x := by omega
  have g := abs_le.mp (diagonal w h i f y₀)
  have k : 46*M^3*x ≤ x^2 := by nlinarith only [xp,l]
  have z := h.first
  rw [abs_of_pos i] at z
  have d := linear_bounds h i
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left
      (show 1≤ c^2 from sq_pos_of_ne_zero w.left) p,
        mul_le_mul_of_nonneg_right d.2.2 (sq_nonneg x),
        mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg x),
        mul_le_mul_of_nonneg_right (show 1≤ M from i) (sq_nonneg x),g.2,k]
  · nlinarith only [mul_le_mul_of_nonneg_left z p,
        mul_le_mul_of_nonneg_right (show 1≤ b from j) (sq_nonneg x),g.1,k]

#print axioms ample
#print axioms ratio
end
end SigmaRedpoll

/- All the coefficients in every local approximation are bounded on the same scale. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

structure Fitted (M x y a : ℤ) : Prop where
  upper : a≤2*M*x^2
  lower : x^2≤2*M*a
  witness : ∃ b c d : ℤ, 0< b ∧ 0< c*d ∧ b*c^2=M ∧ d^2∣M ∧
    |d*x-c*y|≤2*M ∧ |a*c^2-b*x^2|≤23*M^3*x

lemma above (P : Point L t) (l : (1000* |M|)^(2^(k+3)) ≤ |L|) (i : 0< M) :
    (1000*M)^4 < (P.site.q:ℤ) := by
  have p := sample (k:=k+2) P l
  rw [abs_of_pos i] at p
  apply lt_of_le_of_lt _ p
  have a : (4:ℕ)≤2^(k+2) := Nat.pow_le_pow_right (show (2:ℕ)>0 by decide) (Nat.le_add_left 2 k)
  exact pow_le_pow_right₀ (by omega) a

lemma fitted (Y Z : Point L t) (i : 0< M) (l : (1000* |M|)^(2^(k+3)) ≤ |L|)
    (w : Contact c d b s Y.site.q Z.site.q Y.site.a z u v) (q : b*c^2=M) (e : d^2∣M) :
    Fitted M Y.site.q Z.site.q Y.site.a := by
  have x := above Y l i
  have y := stretch (k:=k+2) Z i.ne' l
  have f := (cofactor_pos w q e (Int.natCast_nonneg _) y).1
  have h := bounds w q e
  have p := (ample i x).1
  rw [abs_of_pos i] at y
  have j := ratio w h i f (Int.natCast_nonneg _) x y
  exact ⟨j.1,j.2,b,c,d,f,(affine w h i p y).1,q,e,by
    simpa only [abs_of_pos i] using (approx w h (Int.natCast_pos.mpr Z.safe.2.1.pos)).1,
    diagonal w h i p y⟩

theorem common_fit (w : Path X (n+1)) (e : skip (k+3)+margin≤ n) :
    ∃ G M : ℤ, 0< G ∧ 0< M ∧ L=G^4*M ∧ (1000*M)^(2^(k+3))≤ L ∧
      ∀ j, skip (k+3)+4≤ j → j≤ n →
      Fitted M (X j).site.q (X (j+1)).site.q (X j).site.a := by
  obtain ⟨G,M,g,h,l,u⟩ := suffix w e
  have p := sign (k:=k+2) w e
  have m : 0< M := pos_of_mul_pos_right (h ▸ p : 0< G^4*M) (pow_pos g 4).le
  refine ⟨G,M,g,m,h,by simpa only [abs_of_pos p,abs_of_pos m] using l,?_⟩
  intro j d f
  obtain ⟨c,b,r,s,z,u,v,a,q,t⟩ := u j d (Nat.lt_succ_of_le f)
  exact fitted _ _ m l a q t

#print axioms Fitted
#print axioms above
#print axioms fitted
#print axioms common_fit
end
end SigmaRedpoll

/- The cofactor is also comparable to the square of the next base, giving a bound at the final row. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

lemma across (w : Contact c d b s x y a z u v) (h : Bounds M c d b) (i : 0< M)
    (j : 0< b) (p : 0≤ a) (y₀ : 1000*M< y) :
    a≤2*M*y^2 ∧ y^2≤2*M*a := by
  have yp : 0< y := by omega
  have r := (approx w h yp).2
  rw [abs_of_pos i] at r
  have g := abs_le.mp r
  have k : 10*M*y ≤ y^2 := by nlinarith only [yp,y₀,i]
  have z := h.last
  rw [abs_of_pos i] at z
  have t := linear_bounds h i
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left
      (show 1≤ d^2 from sq_pos_of_ne_zero w.right) p,
        mul_le_mul_of_nonneg_right t.2.2 (sq_nonneg y),
        mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg y),
        mul_le_mul_of_nonneg_right (show 1≤ M from i) (sq_nonneg y),g.2,k]
  · nlinarith only [mul_le_mul_of_nonneg_left z p,
        mul_le_mul_of_nonneg_right (show 1≤ b from j) (sq_nonneg y),g.1,k]

lemma transfer (i : 0< M) (e : 0< x) (f : 0< y) (p : 0< a)
    (u : a≤2*M*y^2) (l : y^2≤2*M*a) (x₀ : x≤2*M*y) (y₀ : y≤3*M*x)
    (h : (a+1)*(x^2+x+1)-1=A*y^2) :
    A≤48*M^3*y^2 ∧ y^2≤48*M^3*A := by
  have j : a*x^2 ≤ A*y^2 := by rw [←h];nlinarith
  have z : A*y^2≤6*a*x^2 := by
    rw [←h]
    have n : x^2+x+1≤3*x^2 := by nlinarith [show 1≤ x from e]
    nlinarith only [mul_le_mul (show a+1≤2*a by omega) n (by positivity) (by positivity)]
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero f.ne')
    apply z.trans
    have v := mul_le_mul (mul_le_mul_of_nonneg_left u (show (0:ℤ)≤6 by decide))
      (pow_le_pow_left₀ e.le x₀ 2) (sq_nonneg _) (by positivity)
    nlinarith only [v]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero f.ne')
    have v := mul_le_mul l (pow_le_pow_left₀ f.le y₀ 2) (sq_nonneg _) (by positivity)
    nlinarith only [v,mul_le_mul_of_nonneg_left j (show 0≤48*M^3 by positivity),
      show 0≤ M^3*a*x^2 by positivity]

#print axioms across
#print axioms transfer
end
end SigmaRedpoll

/- Both rows of an edge lie in a common multiplicative interval around their base square. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

def Band (D : ℤ) (Y : Point L t) :=
  (Y.site.a:ℤ) ≤ D*Y.site.q^2 ∧ (Y.site.q:ℤ)^2≤ D*Y.site.a

lemma pair (Y Z : Point L t) (e₀ : start Z.F=finish Y.F) (i : 0< M)
    (l : (1000* |M|)^(2^(k+3)) ≤ |L|) (w : Contact c d b s Y.site.q Z.site.q Y.site.a z u v)
    (q : b*c^2=M) (e : d^2∣M) :
    Band (48*M^3) Y ∧ Band (48*M^3) Z := by
  have r := fitted _ _ i l w q e
  have x := (ample i (above Y l i)).1
  have y := stretch (k:=k+2) Z i.ne' l
  have f := (cofactor_pos w q e (Int.natCast_nonneg _) y).1
  have h := bounds w q e
  rw [abs_of_pos i] at y
  have z := across w h i f (Int.natCast_nonneg _) y
  have d₀ := linear_bounds h i
  have t := (affine w h i x y).2.1
  have xp : (0:ℤ)< Y.site.q := Int.natCast_pos.mpr Y.safe.2.1.pos
  have yp : (0:ℤ)< Z.site.q := Int.natCast_pos.mpr Z.safe.2.1.pos
  have ap : (0:ℤ)< Y.site.a := Int.natCast_pos.mpr Y.safe.1.pos
  have m : (Y.site.q:ℤ) ≤ 2*M*Z.site.q := by
    have p : 4* |d|≤(Y.site.q:ℤ) := by linarith only [d₀.2.1,x,i]
    apply (le_mul_of_one_le_left xp.le (show 1≤|d| from abs_pos.mpr w.right)).trans
    exact (w.modified p yp.le).trans
      (mul_le_mul_of_nonneg_right (by linarith only [d₀.1] : 2* |c|≤2*M) yp.le)
  have j : 2*M≤48*M^3 := by
    have a := le_self_pow₀ (show 1≤ M from i) (by decide : (3:ℕ)≠0)
    linarith
  exact ⟨⟨r.upper.trans (mul_le_mul_of_nonneg_right j (sq_nonneg _)),
    r.lower.trans (mul_le_mul_of_nonneg_right j ap.le)⟩,
    transfer i xp yp ap z.1 z.2 m t (SigmaPetrel.eval _ _ e₀)⟩

#print axioms Band
#print axioms pair
end
end SigmaRedpoll

/- On the entire suffix the same multiplicative error is less than each base to any prescribed dyadic power. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

def long (k : ℕ) := skip (k+3)+margin
def fromRow (k : ℕ) := skip (k+3)+4

theorem uniform_band (w : Path X K) (e : long k< K) :
    0< L ∧ ∃ D : ℤ, 0< D ∧ (∀ j, D^(2^k) < (X j).site.q) ∧
      ∀ j, fromRow k≤ j → j≤ K → Band D (X j) := by
  cases K with
  | zero => exact (Nat.not_lt_zero _ e).elim
  | succ n =>
    have v : skip (k+3)+margin ≤ n := Nat.le_of_lt_succ e
    obtain ⟨G,M,g,h,l,u⟩ := suffix w v
    have p := sign (k:=k+2) w v
    have m : 0< M := pos_of_mul_pos_right (h ▸ p : 0< G^4*M) (pow_pos g 4).le
    refine ⟨p,48*M^3,by positivity,?_,?_⟩
    · intro j
      have f := sample (k:=k+2) (X j) l
      rw [abs_of_pos m,pow_add,mul_comm ((2:ℕ)^k),pow_mul] at f
      have t : 48*M^3≤(1000*M)^((2:ℕ)^2) := by
        rw [mul_pow]
        have y : M^3≤ M^4 := pow_le_pow_right₀ (show 1≤ M from m) (by decide)
        change 48*M^3 ≤ 1000000000000*M^4
        linarith only [y,pow_pos m 4]
      exact (pow_le_pow_left₀ (by positivity) t _).trans_lt f
    · have t (j : ℕ) (a : fromRow k≤ j) (b : j≤ n) :
          Band (48*M^3) (X j) ∧ Band (48*M^3) (X (j+1)) := by
        obtain ⟨c,d,r,s,z,u,v,f,q,y⟩ := u j a (Nat.lt_succ_of_le b)
        exact pair _ _ (w _ (Nat.lt_succ_of_le b)) m l f q y
      intro j a b
      rcases Nat.eq_or_lt_of_le b with rfl|r
      · have d : 5≤ margin := le_max_left ..
        have y : fromRow k≤ n := (Nat.add_le_add_left (le_trans (by decide : 4≤5) d) _).trans v
        exact (t n y le_rfl).2
      exact (t j a (Nat.le_of_lt_succ r)).1

#print axioms long
#print axioms fromRow
#print axioms uniform_band
end
end SigmaRedpoll

/- Dyadic two-sided bounds at each row of a sufficiently long path. -/

namespace SigmaRedpoll
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open SigmaLoft (Ready Ticket)
open SigmaGannet (cost cost_pos move radius)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p n : ℕ} {X : ℕ → Point L t}
variable {f g : Frame}
variable {a b c d r M m s z u v x y A E B H R S G : ℤ}
open SigmaKittiwake (segment translate)
open SigmaLoft (factor stride first_part later_part dates scaleCap)

lemma comparison {Y : Point L t} (h : Band B Y)
    (u : B^(2^k)<(Y.site.q:ℤ)) :
    Y.site.a^(2^k)< Y.site.q*(Y.site.q^2)^(2^k) ∧
    (Y.site.q^2)^(2^k)< Y.site.q*Y.site.a^(2^k) := by
  have a : (0:ℤ)< Y.site.a := Int.natCast_pos.mpr Y.safe.1.pos
  have x : (0:ℤ)< Y.site.q := Int.natCast_pos.mpr Y.safe.2.1.pos
  have f := pow_le_pow_left₀ a.le h.1 (2^k)
  have l := pow_le_pow_left₀ (sq_nonneg _) h.2 (2^k)
  rw [mul_pow] at f l
  constructor
  · exact_mod_cast f.trans_lt (mul_lt_mul_of_pos_right u (by positivity))
  · exact_mod_cast l.trans_lt (mul_lt_mul_of_pos_right u (by positivity))

theorem square_order (w : Path X K) (e : long k< K) (l : fromRow k≤ j) (v : j≤ K) :
    (X j).site.a^(2^k)<(X j).site.q*((X j).site.q^2)^(2^k) ∧
    ((X j).site.q^2)^(2^k)<(X j).site.q*(X j).site.a^(2^k) := by
  obtain ⟨_,D,_,u,h⟩ := uniform_band w e
  exact comparison (h j l v) (u j)

#print axioms comparison
#print axioms square_order
end
end SigmaRedpoll
