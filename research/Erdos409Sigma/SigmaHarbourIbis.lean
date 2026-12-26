import SigmaCragAll

/-! Bounded recurrence models and their exclusion for three square slots. -/

namespace SigmaShale
noncomputable section
open Filter Finset
open scoped Classical
open SigmaForecast (Vec)
open SigmaProbes (form)
open SigmaEgret (turn Moves)
open SigmaFinch (Displays)
open SigmaEagle (tail)
open SigmaRange (Dash)

structure Model (I : Type) [Fintype I] (x : ℕ → ℕ) (H B h n : ℕ)
    (A : ℕ → Vec I) (R : ℕ → Finset (Vec I)) (C : I → Vec I) (z : Vec I) : Prop where
  high : ∀ j≤ n,x j≤ H
  rough : ∀ j≤ n,SigmaHeavy.Rough B (x j)
  size : ∀ j≤ n,(R j).card≤128
  state : ∀ j≤ n,form (A j) z=x j
  rows : ∀ j≤ n,Displays (fun v => form v z) (R j) (x j)
  inj : ∀ j≤ n,Set.InjOn (fun v => form v z) (R j)
  step : ∀ j≤ n,turn C (A j)=A (h+j)
  moves : ∀ j≤ n,Moves (turn C) (R j) (R (h+j))

def Pattern (I : Type) [Fintype I] (x : ℕ → ℕ) (H B h n : ℕ) :=
  ∃ A R C z,Model I x H B h n A R C z

def Many (I : Type) [Fintype I] (u : Ultrafilter ℕ) (V x p h : ℕ → ℕ) :=
  ∀ b,Dash u V b → ∀ n,Dash u V n → ∀ᶠ i in u,Pattern I (tail x p i) (V i^5) (b i) (h i) (n i)

end
end SigmaShale

namespace SigmaHarbourIbis
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaForecast (Vec)
open SigmaProbes (form)
open SigmaEgret (turn Moves)
open SigmaShale (Model Many)
open SigmaIbis (value Relation start fit display)
open SigmaRecurrence (period tests width)
open SigmaKite (Track Divisors)
open SigmaVojta.Orbit (Chain)
section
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


structure Room (d h H L m B t : ℕ) : Prop extends SigmaIbis.Room d h H L m B t where
  enoughPrimes : period (d+1)*h*128+1+1≤ B
  enoughSteps : period (d+1)*h*128+1≤ t
  enoughRows : 128*(2*(d+1))≤ t

lemma track (w : Model I x H B h m A R C z) (s : Room d h H L m B t)
    (r : Relation d C z) (e : i≤ period (d+1)*h) :
    ∃ f,Track (start x d h) (period (d+1)*h) (d+1) t i f := by
  have a (j) (u : i+j*h≤ m) : (x (i+j*h):ℚ)=value C z (A i) j := by
    rw [value,(following w u).1,w.state _ u]
  obtain ⟨f,k,y⟩ := SigmaIbis.interpolate s.toRoom r (v:=A i)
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
  apply SigmaIbis.interpolate s.toRoom r
  intro j p
  have g := s.index e p
  obtain ⟨k,t,l⟩ := (w.rows _ g).1 _ (member w a g)
  exact ⟨k,(Nat.le_of_dvd (zero_lt_one.trans (y _)) t).trans (w.high _ g),l.symm⟩

theorem divisors (w : Model I x H B h m A R C z) (s : Room d h H L m B t)
    (r : Relation d C z) (y : Chain x) (e : i< period (d+1)*h) :
    ∃ U,Divisors (start x d h) (period (d+1)*h) (period (d+1)*h*128+1) 128 (d+1) t i U := by
  choose! F g using fun v (k : v∈R i) => row w s r y.gt e.le k
  have v : i≤ m := e.le.trans ((Nat.le_add_right _ _).trans s.cover)
  refine ⟨(R i).image F,card_image_le.trans (w.size _ v),?_,?_⟩
  · intro a u
    obtain ⟨v,k,rfl⟩ := mem_image.mp u
    exact (g v k).1
  intro j u
  have b := s.endpoints e.le (u.trans (Nat.le_succ t))
  have a := display (F:=F) (p:=period (d+1)*h*128+1) (t:=j) (following w b).2
    (w.rows _ b) (w.inj _ b) (fun v k => (g v k).2 j (by omega))
    (y.gt _) (fun q k r => s.enoughPrimes.trans_lt (w.rough _ b q k r))
  rw [←y.edge,Nat.cast_add,Nat.cast_one] at a
  unfold start
  rw [←Nat.add_assoc ((d+1)*h) (i+period (d+1)*h*j) 1,show (d+1)*h+(i+period (d+1)*h*j)=i+(d+1+period (d+1)*j)*h by ring]
  exact a

theorem exclude (w : Model I x H B h m A R C z) (s : Room d h H L m B t)
    (r : Relation d C z) (y : Chain x) : False := by
  apply SigmaKite.no_chart (x:=start x d h) (n:=period (d+1)*h) (b:=128) (d:=d+1) (m:=t)
  refine ⟨?_,s.enoughSteps,s.enoughRows,?_,fun _ => track w s r,fun _ => divisors w s r y⟩
  · apply y.inc
    have j : 0< period (d+1)*h := Nat.mul_pos (Nat.factorial_pos _) s.pos
    omega
  have := s.room
  omega

def length (d h : ℕ) := period (d+1)*h*128+1+128*(2*(d+1))
def window (d h H : ℕ) := d+1+period (d+1)*(length d h+1)+tests (d+1)*width (d+1) H
def need (d h H : ℕ) := period (d+1)*h+(window d h H+d)*h + (period (d+1)*h*128+1+1)

lemma room (p : 0< h) (e : (width (d+1) H*H+1)^(d+1)<2^width (d+1) H)
    (v : need d h H≤ m) : Room d h H (window d h H) m m (length d h) := by
  have y : period (d+1)*h*128+1+1≤ m := (Nat.le_add_left _ _).trans v
  refine ⟨⟨p,Nat.le_add_left _ _,e,(Nat.le_add_right _ _).trans v,Nat.le_add_right _ _,
    by omega,?_,?_⟩,y,Nat.le_add_right _ _,Nat.le_add_left _ _⟩ <;> unfold length <;> omega

end

open SigmaRange (Dash)
variable {u : Ultrafilter ℕ} {V p x h : ℕ → ℕ} {I : Type} [Fintype I]

lemma cost (l : Tendsto V u atTop) (s : Dash u V h) (d : ℕ) :
    Dash u V (fun i => need d (h i) (V i^5)) := by
  let r := d+1
  have c := SigmaRange.const l
  have p := (c (period r)).mul s
  have w : Dash u V (fun i => SigmaRecurrence.width r (V i^5)) :=
    (c (2*r)).mul (SigmaRange.fromSlow l (SigmaReach.logs 4))
  have y : Dash u V (fun i => length d (h i)) :=
    (((p.mul (c 128)).succ l).add (c (128*(2*r))) l)
  have t : Dash u V (fun i => window d (h i) (V i^5)) :=
    ((c r).add ((c (period r)).mul (y.succ l)) l).add ((c (tests r)).mul w) l
  exact (p.add ((t.add (c d) l).mul s) l).add (((p.mul (c 128)).succ l).succ l) l

theorem contradiction (s : Chain x) (l : Tendsto V u atTop) (v : Dash u V h)
    (e : ∀ᶠ i in u,0< h i) (y : Many I u V x p h) : False := by
  obtain ⟨m,r,g⟩ := SigmaRange.dominate l (cost l v)
  let S := range (Module.finrank ℚ (Vec I)+1)
  have b : ∀ᶠ i in u,∀ d∈S,
      Room d (h i) (V i^5) (window d (h i) (V i^5)) (m i) (m i) (length d (h i)) := by
    rw [eventually_all_finset]
    intro d _
    filter_upwards [SigmaExclude.fit l d,e,g d] with i f t q
    exact room t f q
  obtain ⟨i,w,A,R,C,z,t⟩ := (b.and (y m r m r)).exists
  obtain ⟨d,c,a⟩ := SigmaIbis.relation C z
  exact exclude t (w d c) a (SigmaCondor.tail s _)

#print axioms SigmaShale.Model
#print axioms SigmaShale.Pattern
#print axioms SigmaShale.Many
#print axioms following
#print axioms track
#print axioms member
#print axioms row
#print axioms divisors
#print axioms exclude
#print axioms room
#print axioms cost
#print axioms contradiction

end
end SigmaHarbourIbis
