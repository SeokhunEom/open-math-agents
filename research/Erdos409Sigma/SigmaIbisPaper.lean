import SigmaEgretPaper
import SigmaKitePaper
import SigmaStrideCeiling

/-! The same recurrence gives polynomials for all divisor rows, and hence a contradiction. -/

/-! Iterating the shift acts bijectively on all rows, with the same action on each state. -/

namespace SigmaIbis
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaForecast (Vec)
open SigmaProbes (form combine compose)
open SigmaEgret (Moves Model Pattern turn)
open SigmaRecurrence (Follows period tests width)
open SigmaKite (Track Chart Divisors ListAt)
variable {d p n m t b k r i j h L H B : ℕ} {I : Type} [Fintype I]
variable {x y a : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {A : ℕ → Vec I} {R : ℕ → Finset (Vec I)} {C : I → Vec I}
variable {z v : Vec I}

lemma following (s : Model I x H B h m A R C z) (t : i+n*h≤ m) :
    (turn C)^[n] (A i)=A (i+n*h) ∧ Moves ((turn C)^[n]) (R i) (R (i+n*h)) := by
  induction n with
  | zero =>
    simp only [zero_mul,add_zero,Function.iterate_zero]
    exact ⟨rfl,Set.injOn_id _,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul,←add_assoc] at t ⊢
    obtain ⟨g,u,w⟩ := ih (by omega)
    obtain ⟨e,y⟩ := s.moves (i+n*h) (by omega)
    have l := s.step (i+n*h) (by omega)
    rw [Nat.add_comm h] at y l
    rw [Function.iterate_succ']
    refine ⟨by rw [Function.comp_apply,g,l],?_,?_⟩
    · apply e.comp u
      exact fun a v => show (turn C)^[n] a∈R (i+n*h) from w ▸ mem_image_of_mem _ v
    rw [←image_image,w,y]

lemma pairing (C : I → Vec I) (v z : Vec I) (n : ℕ) :
    form ((turn C)^[n] v) z=form v ((SigmaStride.turn C)^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply (SigmaStride.turn C)]
    exact (compose _ _ _).trans (ih (SigmaStride.turn C z))

#print axioms following
#print axioms pairing
end
end SigmaIbis

/-! All iterated rows and the original state share a single recurrence, with one bound for the order. -/

namespace SigmaIbis
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaForecast (Vec)
open SigmaProbes (form combine compose)
open SigmaEgret (Moves Model Pattern turn)
open SigmaRecurrence (Follows period tests width)
open SigmaKite (Track Chart Divisors ListAt)
variable {d p n m t b k r i j h L H B : ℕ} {I : Type} [Fintype I]
variable {x y a : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {A : ℕ → Vec I} {R : ℕ → Finset (Vec I)} {C : I → Vec I}
variable {z v : Vec I}

def value (C : I → Vec I) (z v : Vec I) (j : ℕ) : ℚ :=
  form ((turn C)^[j] v) z

def Relation (d : ℕ) (C : I → Vec I) (z : Vec I) :=
  ∃ c : Fin (d+1) → ℚ,∀ v i,value C z v (i+(d+1))=∑ j,c j * value C z v (i+j.val)

lemma relation (C : I → Vec I) (z : Vec I) :
    ∃ d∈range (Module.finrank ℚ (Vec I)+1),Relation d C z := by
  let w := fun i => (SigmaStride.turn C)^[i] z
  obtain ⟨d,a,c,y⟩ := SigmaStride.dependence _ w
  refine ⟨d,a,c,fun v i => ?_⟩
  have k (n : ℕ) : value C z v (i+n)=form ((turn C)^[i] v) (w n) := by
    unfold value
    rw [Nat.add_comm i,Function.iterate_add_apply]
    exact pairing _ _ _ _
  simp only [k]
  exact SigmaStride.form_sum _ w y

lemma relation_at (r : Relation d C z)
    (y : ∀ j≤ L+d,(a j:ℚ)=value C z v j) :
    ∃ c : Fin (d+1) → ℚ,Follows c a L := by
  obtain ⟨c,t⟩ := r
  refine ⟨c,fun i h => ?_⟩
  unfold SigmaRecurrence.atStep
  rw [y _ (by omega),t]
  exact sum_congr rfl fun j _ => by rw [y _ (by omega)]

#print axioms relation
#print axioms relation_at
end
end SigmaIbis

/-! Interpolate every bounded integer row on the same progression. -/

namespace SigmaIbis
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaForecast (Vec)
open SigmaProbes (form combine compose)
open SigmaEgret (Moves Model Pattern turn)
open SigmaRecurrence (Follows period tests width)
open SigmaKite (Track Chart Divisors ListAt)
variable {d p n m t b k r i j h L H B : ℕ} {I : Type} [Fintype I]
variable {x y a : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {A : ℕ → Vec I} {R : ℕ → Finset (Vec I)} {C : I → Vec I}
variable {z v : Vec I}

structure Room (d h H L m B t : ℕ) : Prop where
  pos : 0< h
  tests : SigmaRecurrence.tests (d+1)*width (d+1) H≤ L
  fit : (width (d+1) H*H+1)^(d+1)<2^width (d+1) H
  cover : period (d+1)*h+(L+d)*h≤ m
  enough : d+1+period (d+1)*(t+1)≤ L
  rough : period (d+1)*h*32+1+1≤ B
  long : period (d+1)*h*32+1≤ t
  room : 32*(2*(d+1))≤ t

def fit (d t : ℕ) (C : I → Vec I) (z v : Vec I) (f : ℚ[X]) :=
  f.natDegree≤ d+1 ∧ ∀ j≤ t+1,f.eval (j:ℚ)=value C z v (d+1+period (d+1)*j)

lemma interpolate (s : Room d h H L m B t) (r : Relation d C z)
    (w : ∀ j≤ L+d,∃ a : ℕ,a≤ H ∧ (a:ℚ)=value C z v j) : ∃ f,fit d t C z v f := by
  choose! a e p using w
  obtain ⟨c,y⟩ := relation_at r p
  obtain ⟨f,v,w⟩ := y.pieces e s.tests s.fit (d+1) le_rfl
  refine ⟨f,v,fun j h => ?_⟩
  have i := (Nat.add_le_add_left (Nat.mul_le_mul_left (period (d+1)) h) (d+1)).trans s.enough
  exact (w j i).trans (p _ (i.trans (Nat.le_add_right _ _)))

lemma Room.index (s : Room d h H L m B t) (e : i≤ period (d+1)*h) (w : j≤ L+d) :
    i+j*h≤ m := (Nat.add_le_add e (Nat.mul_le_mul_right h w)).trans s.cover

lemma Room.endpoints (s : Room d h H L m B t) (e : i≤ period (d+1)*h) (w : j≤ t+1) :
    i+(d+1+period (d+1)*j)*h≤ m := by
  apply s.index e
  exact ((Nat.add_le_add_left (Nat.mul_le_mul_left _ w) _).trans s.enough).trans (Nat.le_add_right _ _)

#print axioms interpolate
#print axioms Room.index
#print axioms Room.endpoints
end
end SigmaIbis

/-! Start each phase after a common transient and fit one polynomial for the state. -/

namespace SigmaIbis
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaForecast (Vec)
open SigmaProbes (form combine compose)
open SigmaEgret (Moves Model Pattern turn)
open SigmaRecurrence (Follows period tests width)
open SigmaKite (Track Chart Divisors ListAt)
variable {d p n m t b k r i j h L H B : ℕ} {I : Type} [Fintype I]
variable {x y a : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {A : ℕ → Vec I} {R : ℕ → Finset (Vec I)} {C : I → Vec I}
variable {z v : Vec I}
open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat
open SigmaFinch (Displays)
open SigmaVojta.Orbit (Chain)

def start (x : ℕ → ℕ) (d h : ℕ) := fun i => x ((d+1)*h+i)

lemma track (w : Model I x H B h m A R C z) (s : Room d h H L m B t)
    (r : Relation d C z) (e : i≤ period (d+1)*h) :
    ∃ f,Track (start x d h) (period (d+1)*h) (d+1) t i f := by
  have a (j) (u : i+j*h≤ m) : (x (i+j*h):ℚ)=value C z (A i) j := by
    rw [value,(following w u).1,w.state _ u]
  obtain ⟨f,k,y⟩ := interpolate s r (v:=A i)
    fun j g => ⟨_,w.high _ (s.index e g),a _ (s.index e g)⟩
  refine ⟨f,k,fun j u => ?_⟩
  rw [y j u,←a _ (s.endpoints e u),start]
  congr 2
  ring

lemma member (w : Model I x H B h m A R C z) (e : v∈R i)
    (g : i+j*h≤ m) : (turn C)^[j] v∈R (i+j*h) := by
  rw [←(following w g).2.2]
  exact mem_image_of_mem _ e

lemma row (w : Model I x H B h m A R C z) (s : Room d h H L m B t)
    (r : Relation d C z) (y : ∀ j,1< x j) (e : i≤ period (d+1)*h) (a : v∈R i) :
    ∃ f,fit d t C z v f := by
  apply interpolate s r
  intro j p
  have g := s.index e p
  obtain ⟨k,t,l⟩ := (w.rows _ g).1 _ (member w a g)
  exact ⟨k,(Nat.le_of_dvd (zero_lt_one.trans (y _)) t).trans (w.high _ g),l.symm⟩

#print axioms track
#print axioms member
#print axioms row
end
end SigmaIbis

/-! Transport bijective displays to polynomial values and recover their sum. -/

namespace SigmaIbis
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaForecast (Vec)
open SigmaProbes (form combine compose)
open SigmaEgret (Moves Model Pattern turn)
open SigmaRecurrence (Follows period tests width)
open SigmaKite (Track Chart Divisors ListAt)
variable {d p n m t b k r i j h L H B : ℕ} {I : Type} [Fintype I]
variable {x y a : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {A : ℕ → Vec I} {R : ℕ → Finset (Vec I)} {C : I → Vec I}
variable {z v : Vec I}
open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat
open SigmaFinch (Displays)
open SigmaVojta.Orbit (Chain)

lemma display {U W : Finset (Vec I)} {g : Vec I → Vec I} {F : Vec I → ℚ[X]}
    (a : Moves g U W) (s : Displays (fun v => form v z) W n)
    (u : Set.InjOn (fun v => form v z) W) (e : ∀ v∈U,(F v).eval (t:ℚ)=form (g v) z)
    (y : 1< n) (r : SigmaLoon.Rough (p+1) n) :
    ListAt p t n (U.image F) ∧ (σ 1 n:ℚ)=∑ q ∈ U.image F,q.eval (t:ℚ) := by
  obtain ⟨h,rfl⟩ := a
  have k : Set.InjOn F U := by
    intro v hv w hw t
    apply h hv hw
    apply u (mem_image_of_mem _ hv) (mem_image_of_mem _ hw)
    exact (e _ hv).symm.trans (by rw [t,e w hw])
  refine ⟨⟨y,r,?_,?_⟩,?_⟩
  · intro q j
    obtain ⟨v,d,rfl⟩ := mem_image.mp j
    rw [e v d]
    exact s.1 _ (mem_image_of_mem _ d)
  · intro q j
    obtain ⟨w,d,b⟩ := s.2 q j
    obtain ⟨v,l,rfl⟩ := mem_image.mp d
    exact ⟨_,mem_image_of_mem _ l,(e v l).trans b⟩
  rw [←SigmaFinch.display_sum s u (zero_lt_one.trans y).ne',sum_image h,sum_image k]
  exact sum_congr rfl fun v d => (e v d).symm

#print axioms display
end
end SigmaIbis

/-! Supply all divisor polynomials on each phase and their exact sum. -/

namespace SigmaIbis
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaForecast (Vec)
open SigmaProbes (form combine compose)
open SigmaEgret (Moves Model Pattern turn)
open SigmaRecurrence (Follows period tests width)
open SigmaKite (Track Chart Divisors ListAt)
variable {d p n m t b k r i j h L H B : ℕ} {I : Type} [Fintype I]
variable {x y a : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {A : ℕ → Vec I} {R : ℕ → Finset (Vec I)} {C : I → Vec I}
variable {z v : Vec I}
open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat
open SigmaFinch (Displays)
open SigmaVojta.Orbit (Chain)

theorem divisors (w : Model I x H B h m A R C z) (s : Room d h H L m B t)
    (r : Relation d C z) (y : Chain x) (e : i< period (d+1)*h) :
    ∃ U,Divisors (start x d h) (period (d+1)*h) (period (d+1)*h*32+1) 32 (d+1) t i U := by
  choose! F g using fun v (k : v∈R i) => row w s r y.gt e.le k
  have v : i≤ m := e.le.trans ((Nat.le_add_right _ _).trans s.cover)
  refine ⟨(R i).image F,card_image_le.trans (w.size _ v),?_,?_⟩
  · intro a u
    obtain ⟨v,k,rfl⟩ := mem_image.mp u
    exact (g v k).1
  intro j u
  have b := s.endpoints e.le (u.trans (Nat.le_succ t))
  have a := display (F:=F) (p:=period (d+1)*h*32+1) (t:=j) (following w b).2
    (w.rows _ b) (w.inj _ b) (fun v k => (g v k).2 j (by omega))
    (y.gt _) (fun q k r => s.rough.trans_lt (w.rough _ b q k r))
  rw [←y.edge,Nat.cast_add,Nat.cast_one] at a
  unfold start
  rw [←Nat.add_assoc ((d+1)*h) (i+period (d+1)*h*j) 1,show (d+1)*h+(i+period (d+1)*h*j)=i+(d+1+period (d+1)*j)*h by ring]
  exact a

#print axioms divisors
end
end SigmaIbis

/-! The translated-cycle obstruction rules out any sufficiently long rough matrix model. -/

namespace SigmaIbis
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaForecast (Vec)
open SigmaProbes (form combine compose)
open SigmaEgret (Moves Model Pattern turn)
open SigmaRecurrence (Follows period tests width)
open SigmaKite (Track Chart Divisors ListAt)
variable {d p n m t b k r i j h L H B : ℕ} {I : Type} [Fintype I]
variable {x y a : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {A : ℕ → Vec I} {R : ℕ → Finset (Vec I)} {C : I → Vec I}
variable {z v : Vec I}
open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat
open SigmaFinch (Displays)
open SigmaVojta.Orbit (Chain)

theorem exclude (w : Model I x H B h m A R C z) (s : Room d h H L m B t)
    (r : Relation d C z) (y : Chain x) : False := by
  apply SigmaKite.no_chart (x:=start x d h) (n:=period (d+1)*h) (b:=32) (d:=d+1) (m:=t)
  refine ⟨?_,s.long,s.room,?_,fun _ => track w s r,fun _ => divisors w s r y⟩
  · apply y.inc
    have j : 0< period (d+1)*h := Nat.mul_pos (Nat.factorial_pos _) s.pos
    omega
  have := s.room
  omega

def length (d h : ℕ) := period (d+1)*h*32+1+32*(2*(d+1))
def window (d h H : ℕ) := d+1+period (d+1)*(length d h+1)+tests (d+1)*width (d+1) H
def need (d h H : ℕ) := period (d+1)*h+(window d h H+d)*h + (period (d+1)*h*32+1+1)

lemma room (p : 0< h) (e : (width (d+1) H*H+1)^(d+1)<2^width (d+1) H)
    (v : need d h H≤ m) : Room d h H (window d h H) m m (length d h) :=
  ⟨p,Nat.le_add_left _ _,e,(Nat.le_add_right _ _).trans v,Nat.le_add_right _ _,
    (Nat.le_add_left _ _).trans v,Nat.le_add_right _ _,Nat.le_add_left _ _⟩

#print axioms exclude
#print axioms room
end
end SigmaIbis
