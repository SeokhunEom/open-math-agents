import SigmaShaleHawk

/-! Choose at most three square divisors. In shorter lists the final entry
is repeated, retaining exactly the rows needed to reconstruct all divisors. -/

namespace SigmaShale
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}

variable [Fintype I]

variable {n P U₀ s R : ℕ → ℕ}
open SigmaRobin (Two Witness Side)

def Three (L : ℕ) (c : Machine I d) (v : Vec I) := ∃ e, Cut L c v e ∧ Two L c e.1

def first (L : ℕ) (c : Machine I d) (v : Vec I) :=
  if h : Three L c v then h.choose else SigmaRobin.first L c v

def second (L : ℕ) (c : Machine I d) (v : Vec I) (e : Duo I) :=
  if Three L c v then SigmaRobin.first L c e.1 else SigmaRobin.second L c v e

def third (L : ℕ) (c : Machine I d) (v : Vec I) (e f : Duo I) :=
  if Three L c v then SigmaRobin.second L c e.1 f else f

def Fits (L : ℕ) (c : Machine I d) (v : Vec I) (e f g : Duo I) :=
  (∃ t,Ratio L e (first L c v) t) ∧ (∃ s,Ratio L f (second L c v e) s) ∧
    ∃ t,Ratio L g (third L c v e f) t

def Root (L q : ℕ) := q.Prime ∧ L< q

structure Layout (L n b q c r a s : ℕ) : Prop where
  base : a.Prime
  large : L< a
  one : Root L q
  two : Root L r
  three : Root L s
  state : n=b*q^2
  shape : (b=c ∧ q=r) ∨ b=c*r^2
  tail : (c=a ∧ r=s) ∨ c=a*s^2
  coprime : a≠q ∧ a≠r ∧ a≠s

structure Picked (l : Tendsto V u atTop) (m : ℕ) (Z : I → U u) (C : ℕ → Machine I d)
    (A : ℕ → Vec I) (n : ℕ → ℕ) (e f g : ℕ → Duo I) (b q c r a s : ℕ → ℕ) : Prop where
  left : Actual l Z e b q
  middle : Actual l Z f c r
  right : Actual l Z g a s
  layout : ∀ᶠ i in u,Layout (low m V i) (n i) (b i) (q i) (c i) (r i) (a i) (s i)
  fits : ∀ᶠ i in u,Fits (low m V i) (C i) (A i) (e i) (f i) (g i)

def Aligned (l : Tendsto V u atTop) (m : ℕ) (Z : I → U u) (C : ℕ → Machine I d)
    (A : ℕ → Vec I) (n : ℕ → ℕ) := ∃ e f g b q c r a s,Picked l m Z C A n e f g b q c r a s

#print axioms Three
#print axioms first
#print axioms second
#print axioms third
#print axioms Fits
#print axioms Root
#print axioms Layout
#print axioms Picked
#print axioms Aligned

end
end SigmaShale

