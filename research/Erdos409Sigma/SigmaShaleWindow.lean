import SigmaShaleData
import SigmaHarbourSample

/-! The squared reference level keeps all terms of height at most nine
inside the same fifth power box as in the two-square construction. -/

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

open SigmaHeavy (Rough Simple Balanced)
open SigmaRoute (power)
open SigmaVojta.Orbit (Chain)
open SigmaHarbour (Sample)

structure Window (u : Ultrafilter ℕ) (V x p : ℕ → ℕ) (m : ℕ) : Prop where
  chain : Chain x
  high : ∀ j : Offset u V,SigmaBox.Natural u V (N u (current x p j.val))
  rows : ∀ j : Offset u V,∀ᶠ i in u,∃ h,low m V i≤ h ∧ Rough h (current x p j.val i) ∧
    (Simple (current x p j.val i) ∨ Balanced h (h^9) (current x p j.val i) ∨
      SigmaOutcrop.Seven h (current x p j.val i))

theorem window (s : Sample u x V H K p) (d : 16≤ m) :
    Window u (power 2 V) x p m := by
  have a : 0<2 := by decide
  refine ⟨s.chain,?_,?_⟩
  · intro j
    refine ⟨current x p j.val,?_,rfl⟩
    have z := SigmaHarbour.size s ⟨j.val,(SigmaRoute.short a).mp j.property⟩
    filter_upwards [z,s.top.eventually (eventually_ge_atTop 1)] with i t b
    change current x p j.val i≤(V i^2)^5
    rw [←pow_mul]
    exact t.2.1.trans (Nat.pow_le_pow_right b (by decide))
  intro j
  filter_upwards [SigmaHarbour.shapes s ((SigmaRoute.short a).mp j.property),
    s.top.eventually (eventually_ge_atTop 1)] with i t b
  refine ⟨V i,?_,t⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 8≠0)).mp
  apply (SigmaHeron.upper d (power 2 V) i).trans
  exact Nat.pow_le_pow_right b (by decide : 2≤8)

lemma rough (s : Window u V x p m) (j : Offset u V) :
    ∀ᶠ i in u,Rough (low m V i) (current x p j.val i) := by
  filter_upwards [s.rows j] with i t
  obtain ⟨_,v,e,_⟩ := t
  exact fun q a b => v.trans_lt (e q a b)

#print axioms Window
#print axioms window
#print axioms rough

end
end SigmaShale

