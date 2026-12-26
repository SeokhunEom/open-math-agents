import SigmaShaleData

/-! Three square slots suffice to read the divisor set. Equality of
successive cofactor rows detects the repeated slots. -/

namespace SigmaHarbourPacket
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaQuint (Offset span)
open SigmaIris (current after)
open SigmaProbes (form sample)
open SigmaForecast (Vec Duo Machine readAt)
open SigmaHeron (Plan Actual Reads low)
open SigmaShale (Fits Layout Picked)
open SigmaHeavy (Rough)
open SigmaFinch (Packet Displays Complements twice put single)
variable {u : Ultrafilter ℕ} {V p x n b q c r a s : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {j : Offset u V} {d k m : ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {C : ℕ → Machine I d} {D : ℕ → Vec I}
variable {e f g : ℕ → Duo I} {R : ℕ → Finset (Vec I)}

def supply (C : Machine I d) (e f : Duo I) (R : Finset (Vec I)) :=
  if e.1=f.1 then R else twice C f.2 R

def rows (C : Machine I d) (e f g : Duo I) :=
  twice C e.2 (supply C e f (supply C f g (single C g)))

lemma unit (C : Machine I d) (e f g : Duo I) : C.one∈rows C e f g := by
  have w (A : Vec I) (R : Finset (Vec I)) (s : C.one∈R) : C.one∈twice C A R :=
    mem_union_left _ (mem_union_left _ s)
  have h (a b : Duo I) (R : Finset (Vec I)) (s : C.one∈R) : C.one∈supply C a b R := by
    unfold supply
    split
    · exact s
    exact w _ _ s
  exact w _ _ (h _ _ _ (h _ _ _ (mem_union_left _ (mem_singleton_self _))))

lemma card (C : Machine I d) (e f g : Duo I) : (rows C e f g).card ≤ 128 := by
  have w (A : Vec I) (R : Finset (Vec I)) : (twice C A R).card ≤ 4*R.card := by
    have i := SigmaFinch.size C A (put C A R)
    have q := SigmaFinch.size C A R
    unfold twice
    omega
  have h (a b : Duo I) (R : Finset (Vec I)) : (supply C a b R).card ≤ 4*R.card := by
    unfold supply
    split
    · omega
    exact w _ _
  have a : (single C g).card ≤ 2 := by
    simpa only [single,card_singleton,mul_one] using SigmaFinch.size C g.1 {C.one}
  exact (w _ _).trans (Nat.mul_le_mul_left 4 ((h _ _ _).trans (Nat.mul_le_mul_left 4
    ((h _ _ _).trans (Nat.mul_le_mul_left 4 a)))))

open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

def next (C : Machine I d) (e f g : Duo I) :=
  ∑ v∈(rows C e f g).erase C.one,v

lemma next_value {C : Machine I d} {e f g : Duo I} {X : Vec I} {n y : ℕ}
    (w : Displays (fun t => form t X) (rows C e f g) n)
    (h : Set.InjOn (fun t => form t X) (rows C e f g))
    (o : form C.one X=1) (d : n≠0) (b : y+1=σ 1 n) : form (next C e f g) X=y := by
  have a := SigmaFinch.display_sum w h d
  rw [←b,Nat.cast_add,Nat.cast_one,←sum_erase_add _ _ (unit C e f g),o] at a
  rw [next,SigmaFinch.add_all]
  exact add_right_cancel a

structure Round (L : ℕ) (C : Machine I d) (D X : Vec I) (n y : ℕ) (e f g : Duo I) : Prop where
  input : form D X=n
  output : form (next C e f g) X=y
  actual : ∃ b q c r a s,Layout L n b q c r a s ∧
    readAt e X b q ∧ readAt f X c r ∧ readAt g X a s
  fits : Fits L C D e f g
  rough : Rough L n
  display : Displays (fun t => form t X) (rows C e f g) n
  factors : Complements C D (rows C e f g)
  left : e.2∈rows C e f g
  middle : f.2∈rows C e f g
  right : g.2∈rows C e f g

#print axioms unit
#print axioms card
#print axioms next_value
#print axioms Round

end
end SigmaHarbourPacket
