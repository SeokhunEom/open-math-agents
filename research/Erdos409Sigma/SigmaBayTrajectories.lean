import SigmaBayStart

/-! At fifth-power starts a single subpower sign list gives the trace at every requested subpower horizon. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaFoam (Start Trace)
open SigmaOrbit (boundedHeight)
open SigmaGale (AtMost)
open SigmaDune (Seed)
open SigmaDenominators (nat_mem)
open Polynomial
open Real (log)
variable {J : ℕ → ℤ[X]} {C : ℕ → ℤ}
open SigmaTables (constants constantField)
open SigmaGenericPair (variableAt)
open SigmaFoam (path_small family_int)

theorem trajectories (s : Sample u x V H K p) (v : Start s.top (origin x p) 5 a J)
    (g : Dash u V m) (r : Dash u V y) :
    ∃ C : ℕ → ℤ,Small u V plain C ∧
    ∀ᶠ i in u,Trace (C i) (J i) (a i) (orbit x p i) 5 (m i) (y i) := by
  obtain ⟨W,c,b⟩ := segment s g
  have t := start_close s v c
  obtain ⟨C,e,q⟩ := SigmaFoam.project (Y:=orbit x p) t.seed (g.change c.ge)
    t.small t.deg t.value b (r.change c.ge)
  exact ⟨C,changeList c.top c.lower c.cost e,q⟩

theorem recover (s : Sample u x V H K p) (v : Start s.top (origin x p) 5 a J)
    (g : Dash u V m) :
    SigmaSail.All u (SigmaDune.base s.top a) (fun i => orbit x p i (m i)) := by
  obtain ⟨W,c,b⟩ := segment s g
  have t := start_close s v c
  rw [line_eq s.top c]
  obtain ⟨C,e,q⟩ := SigmaFoam.project (Y:=orbit x p) t.seed (g.change c.ge)
    t.small t.deg t.value b (g.change c.ge)
  have h := family_int (path_small c.top t.small e (g.change c.ge))
    (q.mono fun i r => (r.state (m i) (by omega)).small)
    (q.mono fun i r => (r.state (m i) (by omega)).value)
  have o : ∀ᶠ i in u,Possible (W i) (orbit x p i (m i)) (orbit x p i (m i+1)) :=
    b.mono fun i r => (r (m i) le_rfl).2
  obtain ⟨n,b₀⟩ := h.degree
  exact (SigmaGale.forward t.seed o
    (SigmaFoam.listed t.seed h.small b₀ h.point (o.mono fun _ r => r.size))).1

#print axioms trajectories
#print axioms recover
end
end SigmaBay
