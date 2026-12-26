import SigmaShalePrediction
import SigmaHarbourEgret

/-! A common real sign witness for the cubic relations suffices to exclude
finite capture at the ninth-power scale. No residue hypothesis on the
three square factors is needed. -/

namespace SigmaShale
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaProbes (sample form Relations tensor Cube)
open SigmaWidePath (Tables)
open SigmaForecast (Vec Duo Machine)
open SigmaHeron (Plan)
open SigmaHarbour (Sample source)
open SigmaHolm (Engine Data Prediction)
open SigmaDahlia (Capture)
variable {u : Ultrafilter ℕ} {V H K p x : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)} {d k m : ℕ}
variable {I : Type} [Fintype I] {Z : I → U u} {C : ℕ → Machine I d}

def RealGuards : Prop :=
  ∀ {u : Ultrafilter ℕ} {N : ℕ → ℕ} {I : Type} [Fintype I] {Z : I → U u}
    {W : ℕ → (Cube I → ℚ) → Prop} {E D : ℕ → I → ℚ} (l : Tendsto N u atTop),
    LinearIndependent (Tables l) Z →
    (∀ᶠ i in u,SigmaMinor.Bounded (N i^5) (sample Z i)) →
    Relations u N (tensor Z Z Z) W → Small u N plain E → Small u N plain D →
    (∀ᶠ i in u,form (E i) (sample Z i)=1) → (∀ᶠ i in u,0< form (D i) (sample Z i)) →
    ∃ G : ℕ → I → ℝ,Small u N plain G ∧
      ∀ᶠ i in u,SigmaCairn.Guard (W i) (sample Z i) (E i) (D i) (G i)

theorem prepare (r : RealGuards) (h : Plan l x p T k m Z C) (s : Window u V x p m) :
    ∃ S Y,Data l x p T k m Z C S Y := by
  obtain ⟨S,t⟩ := SigmaHeron.offer h.frame.start
  have g : ∀ᶠ i in u,0< form (S i) (sample Z i) := by
    filter_upwards [t.atPoint] with i y
    rw [y]
    exact_mod_cast lt_trans zero_lt_one (s.chain.gt (p i))
  obtain ⟨Y,w,a⟩ := r l h.frame.free h.bounded h.setup.valid (h.setup.listed.map Machine.one)
    t.1 (SigmaPin.one h.setup.one) g
  exact ⟨S,Y,h,s,t,w,a⟩

theorem realize (r : RealGuards) (s : Sample u x V H K p) (cap : Capture s.top x p) :
    ∃ (T : Set (U u)) (k m : ℕ) (I : Type) (_ : Fintype I) (Z : I → U u)
      (d : ℕ) (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) (a : ℕ),
      Prediction (SigmaRoute.top (by decide : 0<2) s.top) x p T k m Z G D a := by
  obtain ⟨T,v⟩ := source s cap
  obtain ⟨T,k,I,t,Z,w⟩ := SigmaViolet.frame v
  obtain ⟨d,C,h⟩ := SigmaHeron.plan w
  obtain ⟨S,Y,g⟩ := prepare r h (window s h.size)
  obtain ⟨D,f⟩ := g.program
  obtain ⟨a,b⟩ := f.interval w.free g.window
  exact ⟨T,k,_,I,t,Z,d,_,D,a,w,h.size,fun _ => rfl,f,b⟩

theorem obstruction (r : RealGuards) (s : Sample u x V H K p) : ¬Capture s.top x p := by
  intro cap
  obtain ⟨T,k,m,I,t,Z,d,G,D,a,w⟩ := realize r s cap
  exact SigmaHarbourEgret.impossible s w

#print axioms RealGuards
#print axioms prepare
#print axioms realize
#print axioms obstruction

end
end SigmaShale

