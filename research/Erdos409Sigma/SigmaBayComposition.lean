import SigmaBayAffine

/-! The sampled affine return is a polynomial identity on every trace which reaches that time. -/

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

lemma Loop.positive (v : Loop s a J h z) : ∀ᶠ i in u,0<(J i).natDegree := by
  filter_upwards [v.start.value,v.endpt,v.ahead] with i b r t
  by_contra! e
  rw [eq_C_of_natDegree_le_zero e,eval_C] at b r
  have u₀ : x (p i)=x (p i+h i) := Nat.cast_injective (b.symm.trans r)
  have y := s.chain.inc.injective u₀
  omega

theorem Loop.composition (v : Loop s a J h z) (r : Affine s a z F)
    (c : Small u V plain C) (d : ∀ᶠ i in u,h i≤ m i)
    (w : ∀ᶠ i in u,Trace (C i) (J i) (a i) (orbit x p i) 5 (m i) (y i)) :
    ∀ᶠ i in u,up (path (C i) (J i) (h i))=(up (J i)).comp (F i) := by
  have t := family_int (path_small s.top v.start.small c v.gap)
    ((w.and d).mono fun i g => (g.1.state (h i) (g.2.trans (Nat.le_succ _))).small)
    ((w.and d).mono fun i g => (g.1.state (h i) (g.2.trans (Nat.le_succ _))).value)
  have j := (v.start.small.pair r.listed).map (fun b => (up b.1).comp b.2)
  obtain ⟨k,b⟩ := t.degree
  refine SigmaFoam.identity (n:=6) v.start.seed t.small j b ?_ ?_
  · filter_upwards [v.start.deg,r.degree] with i l e
    rw [natDegree_comp]
    exact ((Nat.mul_le_mul (natDegree_map_le.trans l) e).trans_lt (by decide : 5*1<6))
  filter_upwards [t.point,r.point,v.endpt] with i f l o
  rw [eval_comp,l,up_eval.mpr o,f]

#print axioms Loop.positive
#print axioms Loop.composition
end
end SigmaBay
