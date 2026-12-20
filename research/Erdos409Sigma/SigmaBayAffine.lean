import SigmaBayLoop

/-! The returned parameter has an affine expression over the table field with subpower slope denominator. -/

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

structure Affine (s : Sample u x V H K p) (a z : ℕ → ℕ) (F : ℕ → ℚ[X]) : Prop where
  listed : Small u V plain F
  degree : ∀ᶠ i in u,(F i).natDegree≤1
  point : ∀ᶠ i in u,eval (a i:ℚ) (F i)=(z i:ℚ)
  denom : Dash u V (fun i => ((F i).coeff 1).den)

variable {s : Sample u x V H K p}

theorem Loop.affine (v : Loop s a J h z) : ∃ F,Affine s a z F := by
  obtain ⟨f,w,e⟩ := SigmaGale.polynomial v.start.seed v.member v.size
  obtain ⟨F,c⟩ := SigmaFoam.realize f
  refine ⟨F,c.small,c.degree w,mk_eq_mk.mp ((c.evaluate a).trans e),?_⟩
  obtain ⟨P,b⟩ := SigmaGale.axis_exists v.start.seed
  have t : liftQ u (fun i => (F i).coeff 1)∈regular s.top := by
    rw [c.2]
    exact SigmaFoam.regular_coeff b (by rw [e];exact v.size.1) 1
  apply SigmaFoam.dash_height s.top (.of_forall fun i => ((F i).coeff 1).den_pos)
  have r := SigmaDenominators.cheap_mk.mp (mem_regular.mp t)
  intro ε j
  filter_upwards [r ε j] with i k
  rw [log_nat (Rat.den_pos _).ne']
  exact k

#print axioms Affine
#print axioms Loop.affine
end
end SigmaBay
