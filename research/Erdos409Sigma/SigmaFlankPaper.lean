import SigmaValleyPaper

/-! For a cubic with even high coefficients the base residue is determined at a unit step. -/

namespace SigmaFlank
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse SigmaValley
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma times_four (h : whole x) : Four (4*x) := by
  rwa [Four,mul_div_cancel_left₀ _ (by norm_num : (4:ℚ)≠0)]

lemma input_four (u : UnitTwo ((x+1)/2)) : Four (x-1) := by
  unfold Four
  rw [show (x-1)/4=((x+1)/2-1)/2 by ring]
  exact u

lemma reading (h : Move P Q q r m w) (l : UnitTwo m) (a : Low (P.coeff 3))
    (b : Low (P.coeff 2)) : Four (q+1-(P.coeff 3+P.coeff 2)) := by
  have d : Tile P Q q r (P.coeff 3/2) (P.coeff 2/2) ((m-1)/2) (w/2) :=
    ⟨by rw [show 1+2*((m-1)/2)=m by ring,show 2*(w/2)=w by ring];exact h,
      by ring,by ring,a,b,l,h.even_root l⟩
  have y := d.e
  have z := d.g
  have j := d.sc
  have k := j.K
  have v := j.J
  have p := times_four (x:=SigmaHinge.rate (P.coeff 3/2) (P.coeff 2/2) (w/2))
    (by unfold SigmaHinge.rate;over_two)
  have f := times_four (x:=SigmaHinge.flat (P.coeff 3/2) (P.coeff 2/2) (w/2))
    (by unfold SigmaHinge.flat;over_two)
  have w₁ := two_low a (odd_sub (power h.l 3) one)
  have w₂ := two_low b (odd_sub (power h.l 2) one)
  convert (((w₁.add w₂).add (p.mul h.l.unit.le)).add f).sub (input_four h.a) using 1
  rw [d.eval,cub]
  ring

end
end SigmaFlank

/-! A unit step increases the base, modulo four, by the next leading coefficient. -/

namespace SigmaFlank
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse SigmaValley
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma shift_sum (h : Move P Q q r m w) (l : UnitTwo m)
    (b : Low (P.coeff 3)) (c : Low (Q.coeff 2)) :
    Four (P.coeff 3+P.coeff 2-Q.coeff 2) := by
  have g := h.quad
  unfold middle at g
  convert (two_low c (odd_sub (power l 4) one)).sub
    ((two_low b (h.even_root l)).left (whole.num 5)) using 1
  linear_combination g

lemma shift (h : Move P Q q r m w) (j : Move Q R r p n v)
    (l : UnitTwo m) (s : UnitTwo n) (a : Low (Q.coeff 3)) (b : Low (Q.coeff 2)) :
    Four (r-q-Q.coeff 3) := by
  obtain ⟨e,f⟩ := h.even_top j l s
  convert ((reading j s a b).sub (reading h l e f)).sub (shift_sum h l e b) using 1
  ring

lemma cycle {T U : ℚ[X]} (h : Move P Q q r m w) (j : Move Q R r p n v)
    (o : Move R T p x a b) (f : Move T U x y u t)
    (l : UnitTwo m) (s : UnitTwo n) (e : UnitTwo a) (g : UnitTwo u) :
    Four (p-q) := by
  obtain ⟨c,d⟩ := j.even_top o s e
  obtain ⟨i,z⟩ := o.even_top f e g
  have q₀ := two_low i (odd_sub (power s 5) (odd_neg one))
  convert ((shift h j l s c d).add (shift j o s e i z)).add q₀ using 1
  rw [j.lead]
  ring

end
end SigmaFlank

/-! At every unit step before a reversal the two leading coefficients vanish modulo four. -/

namespace SigmaFlank
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse SigmaValley
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

def Blank (P : ℚ[X]) := Four (P.coeff 3) ∧ Four (P.coeff 2)

lemma quiet (a : Quiet P u) : Blank P := by
  constructor
  · have d := two_low a.small a.low
    rwa [div_mul_cancel₀ _ a.nz] at d
  have d := two_low a.middle a.low
  rwa [div_mul_cancel₀ _ a.nz] at d

lemma back (h : Move P Q q r m w) (l : UnitTwo m) (a : Blank Q) : Blank P := by
  have g : Four (P.coeff 3) := by rw [h.lead];exact a.1.mul (power l 5).unit.le
  refine ⟨g,?_⟩
  convert ((shift_sum h l g.low a.2.low).add a.2).sub g using 1
  ring

lemma forbid (h : Move P Q q r m w) (z : Passage k Q r R p) (a : Quiet R v) (b : whole p) :
    ¬Low m := by
  intro t
  cases z with
  | done => exact no_down h a.stable t
  | step j u => exact u.no_mark a b (h.mark j t)

lemma recover (h : Move P Q q r m w) (z : Passage k Q r R p) (a : Quiet R v) (b : whole p)
    (y : ¬High m) : Blank P ∧ UnitTwo m := by
  induction z generalizing P q m w with
  | done =>
    have l := ((cases2 m).resolve_left (no_down h a.stable)).resolve_right y
    exact ⟨back h l (quiet a),l⟩
  | step j u ih =>
    have g := forbid h (.step j u) a b
    have l := ((cases2 m).resolve_left g).resolve_right y
    exact ⟨back h l (ih j a b (fun e => g (expand_back h j e))).1,l⟩

end
end SigmaFlank

/-! Convert a local difference divisible by four into an equality of natural residues. -/

namespace SigmaFlank
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse SigmaValley
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma digits {x y : ℕ} (a : Four ((x:ℚ)-y)) : x%4=y%4 := by
  have t : Near (2^1) ((x:ℚ)/2^0) y := by
    rw [pow_zero,div_one,pow_one]
    exact ⟨whole.nat _,whole.nat _,a.half⟩
  simpa only [show 2^(1+1)=4 by rfl,pow_zero,one_mul,Nat.ModEq] using
    (decode (f:=0) (r:=1) t)

lemma neg {x : ℕ} (a : Four ((x:ℚ)+1)) : x%4=3 := by
  have t : Four (((x+1:ℕ):ℚ)-(0:ℕ)) := by simpa using a
  have := digits t
  omega

lemma prior (h : Move P Q q r m w) (z : Passage k Q r R p) (a : Quiet R v) (b : whole p)
    (y : ¬High m) : Four (q+1) := by
  obtain ⟨⟨c,d⟩,l⟩ := recover h z a b y
  simpa only [sub_add_cancel] using (reading h l c.low d.low).add (c.add d)

lemma preceding {T : ℚ[X]} (h : Move P Q q r m w) (j : Move Q R r p n t)
    (z : Passage k R p T x) (a : Quiet T v) (b : whole x) : ¬High n :=
  fun e => forbid h (.step j z) a b (expand_back h j e)

end
end SigmaFlank

/-! The full cubic stretch before an internal reversal has residue three modulo four. -/

namespace SigmaFlank
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse SigmaValley
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}
variable {ρ : ℚ}

include p

lemma leading (s : 2≤ i) (u : i< j) (b : j< k) (h : Back (F j))
    (a₀ : ∀ l,i≤ l → l< j → Cubic (F l)) : q i%4=3 := by
  obtain ⟨_,_,x⟩ := entering p (by omega) b h
  obtain ⟨_,_,y⟩ := p.output b h
  have w := before x y
  by_cases e : i=j-1
  · rw [e]
    exact neg (turn x y).2.2.2.2.2.2
  have a₁ := a₀ i le_rfl u
  have a₂ := a₀ (i+1) (by omega) (by omega)
  obtain ⟨_,_,t⟩ := p.normal (by omega) a₁ a₂
  have z := p.segment (i:=i+1) (l:=j-1-(i+1)) (by omega)
    (fun l v f => a₀ l (by omega) (by omega))
  rw [show i+1+(j-1-(i+1))=j-1 by omega] at z
  apply neg
  apply prior t z w x.old.unit.le
  cases i with
  | zero => omega
  | succ d =>
    rcases either p (i:=d) (by omega) with c|c
    · obtain ⟨_,_,g⟩ := p.normal (by omega) c a₁
      exact preceding g t z w x.old.unit.le
    obtain ⟨_,_,v⟩ := entering p (by omega) (by omega) c
    obtain ⟨_,_,o⟩ := p.output (by omega) c
    exact no_up t (after v o).stable

end
end SigmaFlank

/-! All bases from row two up to the last reversal are equal modulo four. -/

namespace SigmaFlank
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse SigmaValley
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}
variable {ρ : ℚ}

include p

theorem earlier (s : 2≤ i) (u : i< j) (b : j< k) (h : Back (F j)) : q i%4=3 := by
  classical
  have f : ∃ l,i< l ∧ Back (F l) := ⟨j,u,h⟩
  obtain ⟨v,g⟩ := Nat.find_spec f
  have t := (Nat.find_min' f (m:=j) ⟨u,h⟩).trans_lt b
  have y (m) (e : i< m) (c : m< Nat.find f) : ¬Back (F m) :=
    fun a => Nat.find_min f c ⟨e,a⟩
  by_cases z : Back (F i)
  · have w := (SigmaValley.last p (i:=i) (j:=Nat.find f) ⟨by omega,v,t,z,g,y⟩).1
    have a₀ := p.mod4 i (u.trans b)
    omega
  apply leading p s v t g
  intro l a₁ a₂
  apply (either p (i:=l) (by omega)).resolve_right
  rcases a₁.eq_or_lt with rfl|e
  · exact z
  exact y l e a₂

lemma away (s : 2≤ i) (h : q i%4≠q (i+2)%4) :
    ∀ l,i+2< l → l< k → Cubic (F l) := by
  intro l x y
  apply (either p y.le).resolve_right
  intro z
  exact h ((earlier p s (by omega) y z).trans (earlier p (i:=i+2) (by omega) x y z).symm)

end
end SigmaFlank

/-! Two distant changes of parity class cannot appear within a single cubic block. -/

namespace SigmaFlank
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse SigmaValley
open SigmaTern (D S Hc nz)
variable {k l : ℕ}
variable {G : ℕ → ℚ[X]} {q : ℕ → ℕ} {Y W : Row} {i j : ℕ}
variable (p : Walk k G (fun n => (q n:ℚ)) Y W)

include p

lemma clean (b : i+4≤ k) (a : ∀ l,i≤ l → l≤ i+3 → UnitTwo (Y l)) :
    q i%4=q (i+2)%4 := by
  symm
  apply digits
  exact cycle (p i (by omega)) (p (i+1) (by omega)) (p (i+2) (by omega))
    (p (i+3) (by omega)) (a i le_rfl (by omega)) (a (i+1) (by omega) (by omega))
    (a (i+2) (by omega) (by omega)) (a (i+3) (by omega) (by omega))

lemma contraction (o : 0< i) (b : i+4≤ k) (h : q i%4≠q (i+2)%4) :
    ∃ l,l≤ i+3 ∧ Low (Y l) := by
  by_contra! u
  apply h
  apply clean p b
  intro l x y
  rcases cases2 (Y l) with t|t|t
  · exact (u l y t).elim
  · exact t
  cases l with
  | zero => omega
  | succ l => exact (u l (by omega) (expand_back (p l (by omega)) (p (l+1) (by omega)) t)).elim

lemma ending (o : 0< i) (c : i+5≤ j) (b : j+5≤ k) (h : q i%4≠q (i+2)%4) :
    q j%4=q (j+2)%4 := by
  obtain ⟨l,v,t⟩ := contraction p o (by omega) h
  exact clean p (by omega) fun n g a => p.tail t (by omega) (by omega)

end
end SigmaFlank

/-! Three separated changes of residue class are impossible in a quintic walk. -/

namespace SigmaFlank
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse SigmaValley
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}
variable {ρ : ℚ}

def Irregular (q : ℕ → ℕ) (i : ℕ) := q i%4≠q (i+2)%4

def Pattern (k : ℕ) (q : ℕ → ℕ) :=
  ∃ i j l,2≤ i ∧ i+4≤ j ∧ j+5≤ l ∧ l+6≤ k ∧ Irregular q i ∧ Irregular q j ∧ Irregular q l

include p

lemma rest (h : 2≤ i) (e : Irregular q i) :
    ∃ Y W,Walk (k-(i+4)) (fun j => (F (i+3+j)).2)
      (fun j => (q (i+3+j):ℚ)) Y W := by
  have z : ∀ j< k-(i+4),∃ m w,
      Move (F (i+3+j)).2 (F (i+3+(j+1))).2 (q (i+3+j)) (q (i+3+(j+1))) m w :=
    fun j b => p.normal (i:=i+3+j) (by omega) (away p h e _ (by omega) (by omega))
      (away p h e _ (by omega) (by omega))
  choose! Y W v using z
  exact ⟨Y,W,v⟩

theorem five : ¬Pattern k q := by
  rintro ⟨i,j,l,s,a₁,a₂,b,h,t,u⟩
  obtain ⟨Y,W,z⟩ := rest p s h
  have v := ending (q:=fun n => q (i+3+n)) (i:=j-(i+3)) (j:=l-(i+3))
    z (by omega) (by omega) (by omega)
  rw [show i+3+(j-(i+3))=j by omega,show i+3+(j-(i+3)+2)=j+2 by omega,
    show i+3+(l-(i+3))=l by omega,show i+3+(l-(i+3)+2)=l+2 by omega] at v
  exact u (v t)

end
end SigmaFlank

/-! Exclude the same pattern for every recorded path of total degree four or five. -/

namespace SigmaFlank
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend SigmaPulse SigmaValley
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}
variable {ρ : ℚ}

def Fitted (k : ℕ) (q a : ℕ → ℕ) :=
  ∃ (F : ℕ → Frame) (T : ℕ → ℕ), SigmaTurning.Walk F T k ∧
    (∀ i≤ k, Record (F i) (T i) (q i) (a i))

theorem exclude (n : 22≤ N) (w : Run N k q a) (e : ∀ i< k,a i%4=1)
    (g : Fitted k q a) : ¬Pattern k q := by
  obtain ⟨Z,W,z,t⟩ := g
  rcases (z.model 0 (Nat.zero_le _)).positive.2.2 with b|b
  · rintro ⟨i,j,l,s,v,f,r,h,_,_⟩
    exact h (SigmaDyadic.prime_constant (i:=i) (j:=i+2) (by omega : 2≤ N)
      z b w t e (by omega) (by omega) (by omega))
  exact five (F:=Z) (T:=W) ⟨n,z,b,w,t,e⟩

def ThreeChanges (k : ℕ) (q : ℕ → ℕ) :=
  ∃ i j l,4≤ i ∧ i+4≤ j ∧ j+5≤ l ∧ l+6≤ k ∧ Irregular q i ∧ Irregular q j ∧ Irregular q l

lemma inner (g : ThreeChanges k q) (b : r≤2) : Pattern k (fun m => q (r+m)) := by
  obtain ⟨i,j,l,s,v,f,a₀,h,t,u⟩ := g
  refine ⟨i-r,j-r,l-r,by omega,by omega,by omega,by omega,?_⟩
  simp only [Irregular]
  rw [←add_assoc r (i-r),←add_assoc r (j-r),←add_assoc r (l-r),
    Nat.add_sub_of_le (by omega : r≤ i),Nat.add_sub_of_le (by omega : r≤ j),
    Nat.add_sub_of_le (by omega : r≤ l)]
  exact ⟨h,t,u⟩

end
end SigmaFlank

/-! The signed differences on an outgoing edge are determined by the initial pair. -/

namespace SigmaFlank
noncomputable section
open Finset Filter Polynomial SigmaTurning
open scoped Classical
variable {N B k n i j d q₀ a₀ q₁ a₁ : ℕ}
variable {q a : ℕ → ℕ} {A : Finset Frame}

def Next (q a : ℕ) (v : ℕ × ℕ) :=
  v.1.Prime ∧ v.2.Prime ∧ v.2*v.1^2+1=(a+1)*(q^2+q+1)

def change (x : ℕ × ℕ) : ℤ × ℤ :=
  if h : ∃ v,Next x.1 x.2 v then ((h.choose.1:ℤ)-x.1,(h.choose.2:ℤ)-x.2) else (0,0)

lemma unique (p : q₀.Prime) (s : a₀.Prime) (t : q₁.Prime) (b : a₁*q₁^2=a₀*q₀^2) :
    q₁=q₀ ∧ a₁=a₀ := by
  have f : q₁^2 ∣ a₀*q₀^2 := ⟨a₁,b.symm.trans (mul_comm _ _)⟩
  have g : q₁ ∣ q₀ := by
    rcases t.dvd_mul.mp (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) f) with h|h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq t s).mp h
      rw [sq] at f
      exact t.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left t.pos f)
    exact t.dvd_of_dvd_pow h
  obtain rfl := (Nat.prime_dvd_prime_iff_eq t p).mp g
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (pow_pos t.pos 2) b⟩

def diff (q a : ℕ → ℕ) (i : ℕ) : ℤ × ℤ :=
  ((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)

lemma change_eq (w : Run N k q a) (g : i< k) : change (q i,a i)=diff q a i := by
  have t := w.row (i+1) g
  have u := w.step i g
  unfold change diff
  split
  · rename_i h
    obtain ⟨r,p⟩ := unique t.primeQ t.primeA h.choose_spec.1
      (Nat.add_right_cancel (h.choose_spec.2.2.trans u.symm))
    rw [r,p]
  · rename_i h
    exact (h ⟨(q (i+1),a (i+1)),t.primeQ,t.primeA,u⟩).elim

end
end SigmaFlank

/-! A power saving list of signed differences valid at all lengths for a growing family of charts. -/

namespace SigmaFlank
noncomputable section
open Finset Filter Polynomial SigmaTurning
open scoped Classical
variable {N B k n i j d q₀ a₀ q₁ a₁ : ℕ}
variable {q a : ℕ → ℕ} {A : Finset Frame}

set_option exponentiation.threshold 1300 in
lemma saving (s : Scale B N) (b : 4^52≤ B) (m : ∀ f∈A,Model f) (g : A.card^52≤ N) :
    ((pool B A).image change).card^1248≤ N^1247 := by
  have c : (pool B A).card^52≤ B^1247 := by
    apply (Nat.pow_le_pow_left (s.pool_bound m) 52).trans
    rw [mul_pow,mul_pow,mul_pow,←pow_mul]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
      (g.trans s.upper) (g.trans s.upper)) b)).trans
    rw [←pow_add,←pow_succ,←pow_add]
  apply (Nat.pow_le_pow_left card_image_le 1248).trans
  rw [show 1248=52*24 by rfl,pow_mul]
  apply (Nat.pow_le_pow_left c 24).trans
  rw [←pow_mul,mul_comm 1247,pow_mul]
  exact Nat.pow_le_pow_left s.lower _

theorem graphs : ∀ᶠ N : ℕ in atTop,∀ A : Finset Frame,A.card^52≤ N →
    (∀ f∈A,Model f) → ∃ S : Finset (ℤ × ℤ),S.card^1248≤ N^1247 ∧
      ∀ k q a,Run N k q a → (∀ i< k,a i%4=1) → (∀ i≤ k,View A (q i) (a i)) →
      Pattern k q → ∃ i< k,diff q a i∈S := by
  filter_upwards [scales (4^52),eventually_ge_atTop 22] with N v t
  obtain ⟨B,b,r⟩ := v
  intro A g m
  refine ⟨_,saving r b m g,?_⟩
  intro k q a w e u h
  unfold View at u
  choose! F c Z y using u
  by_contra! o
  apply exclude t w e _ h
  refine ⟨F,Z,w.walk r (by omega) (fun i j => m _ (c _ j)) y ?_,y⟩
  intro i j z
  apply o i j
  rw [←change_eq w j]
  exact mem_image_of_mem _ (loss_mem (c i j.le) (c (i+1) j) z)

end
end SigmaFlank

#print axioms SigmaFlank.cycle
#print axioms SigmaFlank.earlier
#print axioms SigmaFlank.ending
#print axioms SigmaFlank.five
#print axioms SigmaFlank.exclude
#print axioms SigmaFlank.change_eq
#print axioms SigmaFlank.graphs
