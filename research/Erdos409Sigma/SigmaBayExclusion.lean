import SigmaBayBands

/-! A sampled quintic start cannot be algebraic over any one positive integer of height exponent at most one. -/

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
variable {D q r : ℕ → ℕ} {F : ℕ → ℚ[X]}
open SigmaFoam (up up_eval path)
open SigmaDenominators (regular mem_regular)
variable {s : Sample u x V H K p}
open IntermediateField

theorem exclusion (s : Sample u x V H K p) (miss : ∀ j,¬Squarefree (x j))
    (t : ∀ᶠ i in u,0< a i) (b : boundedHeight s.top (rate V) (N u a)) :
    N u (origin x p)∉SigmaDune.base s.top a := by
  intro h
  have w : Broad u V (origin x p) := s.wide ((SigmaRange.const s.top 0).small s.top)
  have v := SigmaGale.seed t b w h
  have r : ∀ᶠ i in u,Possible (V i) (origin x p i) (x (p i+1)) := by
    filter_upwards [s.runs,s.long.eventually (eventually_gt_atTop 0)] with i k e
    exact k.steps 0 e
  have g := (SigmaGale.forward v r h).1
  have c {q : ℕ → ℕ} (j : ∀ᶠ i in u,InBand V H K q x p i) :
      N u q∈constantField s.top := by
    have y := g q (j.mono fun _ l => l.2.2)
    by_contra n
    have m : N u q∉(constantField s.top).acl :=
      fun e => n (SigmaTables.algebraic (mem_acl.mp e))
    apply independent s miss j
    change N u (origin x p)∈SigmaQuota.line (constantField s.top) (N u q)
    rw [SigmaQuota.exchange (x:=N u a) y m]
    exact h
  obtain ⟨A,Q,R,i,j,k,o⟩ := bands s
  apply independent s miss i
  rw [o]
  exact SigmaQuota.lower (constantField s.top) (variableAt u A)
    (mul_mem (c i) (pow_mem (mul_mem (c j) (c k)) 2))

#print axioms exclusion
end
end SigmaBay
