import SigmaShaleEngine

/-! An input and a complete list of divisors at each short position. -/

namespace SigmaHolm
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaQuint (Offset)
open SigmaWidePath (Tables)
open SigmaProbes (sample)
open SigmaForecast (Vec Duo)
open SigmaViolet (Frame)
open SigmaHeron (low)
open SigmaShale (Window)
open SigmaHarbourPacket (Round)
open SigmaEagle (tail)
open SigmaRange (Dash)
variable {u : Ultrafilter ℕ} {V p x b : ℕ → ℕ} {l : Tendsto V u atTop}
variable {d m : ℕ} {I : Type} [Fintype I] {Z : I → U u}
variable {G : ℕ → Engine I d} {D : ℕ → ℕ → Duo I}

def Program (u : Ultrafilter ℕ) (V x p : ℕ → ℕ)
    (Z : I → U u) (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) :=
  Small u V plain G ∧ Small u V plain D ∧ ∀ j : Offset u V,
    ∀ᶠ i in u,Run (G i) (sample Z i) (tail x p i) (D i) (j.val i)

def divs (G : Engine I d) (D : ℕ → Duo I) (j : ℕ) :=
  SigmaHarbourPacket.rows G.rule (D (3*j)) (D (3*j+1)) (D (3*j+2))

lemma card (G : Engine I d) (D : ℕ → Duo I) (j : ℕ) :
    (divs G D j).card ≤ 128 := SigmaHarbourPacket.card _ _ _ _

lemma Program.listed (s : Program u V x p Z G D) (l : Tendsto V u atTop) (t : Dash u V b) :
    Small u V plain (fun i => divs (G i) (D i) (b i)) :=
  ((s.1.pair s.2.1).pair (t.small l)).map fun a => divs a.1.1 a.1.2 a.2

lemma Program.listed_input (s : Program u V x p Z G D) (l : Tendsto V u atTop) (t : Dash u V b) :
    Small u V plain (fun i => input (G i) (D i) (b i)) :=
  ((s.1.pair s.2.1).pair (t.small l)).map fun a => input a.1.1 a.1.2 a.2

structure Correct (V x p : ℕ → ℕ) (Z : I → U u)
    (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) (i j : ℕ) : Prop where
  round : Round (G i).low (G i).rule (input (G i) (D i) j) (sample Z i)
    (tail x p i j) (tail x p i (j+1)) (D i (3*j)) (D i (3*j+1)) (D i (3*j+2))
  injective : Set.InjOn (SigmaFinch.read Z i) (divs (G i) (D i) j)
  bound : tail x p i j ≤ V i^5

lemma Program.correct (s : Program u V x p Z G D) (w : LinearIndependent (Tables l) Z)
    (r : Window u V x p m) (t : Dash u V b) :
    ∀ᶠ i in u,Correct V x p Z G D i (b i) := by
  have g := s.2.2 ⟨b+1,t.succ l⟩
  have v := SigmaFinch.distinct l w (s.listed l t) (c:=128)
    (Eventually.of_forall fun i => card _ _ _)
  obtain ⟨y,e,a⟩ := r.high ⟨b,t⟩
  have f : ∀ᶠ i in u,(y i:ℚ)=tail x p i (b i) := mk_eq_mk.mp a
  filter_upwards [g,v,e,f] with i h q k j
  exact ⟨h _ (Nat.lt_succ_self _),q,(Nat.cast_injective (R:=ℚ) j) ▸ k⟩

theorem Program.interval (s : Program u V x p Z G D) (w : LinearIndependent (Tables l) Z)
    (r : Window u V x p m) :
    ∃ a : ℕ,∀ᶠ i in u,∀ j : ℕ,j^(a+1)≤ V i → Correct V x p Z G D i j :=
  SigmaRepeat.power l fun _ t => s.correct w r t

structure Prediction (l : Tendsto V u atTop) (x p : ℕ → ℕ) (T : Set (U u))
    (k m : ℕ) (Z : I → U u) (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) (a : ℕ) : Prop where
  frame : Frame l x p T k Z
  large : 16≤ m
  cut : ∀ i,(G i).low=low m V i
  program : Program u V x p Z G D
  works : ∀ᶠ i in u,∀ j : ℕ,j^(a+1)≤ V i → Correct V x p Z G D i j

#print axioms Program
#print axioms divs
#print axioms card
#print axioms Program.listed
#print axioms Program.listed_input
#print axioms Correct
#print axioms Program.correct
#print axioms Program.interval
#print axioms Prediction

end
end SigmaHolm
