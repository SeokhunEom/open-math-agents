import SigmaBayIndependent

/-! The starting value is a product of five balanced divisors in the original interval. -/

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

theorem bands (s : Sample u x V H K p) :
    ∃ a q r, (∀ᶠ i in u,InBand V H K a x p i) ∧ (∀ᶠ i in u,InBand V H K q x p i) ∧
    (∀ᶠ i in u,InBand V H K r x p i) ∧
    N u (origin x p)=N u a*(N u q*N u r)^2 := by
  have v : ∀ᶠ i in u,∃ a q r : ℕ,
      V i< a ∧ a≤ H i^(K i+16) ∧ V i< q ∧ q≤ H i^(K i+16) ∧ V i< r ∧ r≤ H i^(K i+16) ∧
      x (p i)=a*(q*r)^2 := by
    filter_upwards [s.runs] with i e
    obtain ⟨a,q,r,_,_,_,_,_,_,_,_,_,j,b,t,y,z,w,d⟩ := e.triple
    exact ⟨a,q,r,j,b.le,t,y.le,z,w.le,d⟩
  choose! a q r g using fun i (h : ∃ a q r : ℕ,
      V i< a ∧ a≤ H i^(K i+16) ∧ V i< q ∧ q≤ H i^(K i+16) ∧ V i< r ∧ r≤ H i^(K i+16) ∧
      x (p i)=a*(q*r)^2) => h
  refine ⟨a,q,r,?_,?_,?_,?_⟩
  · filter_upwards [v] with i e
    obtain ⟨j,b,_,_,_,_,d⟩ := g i e
    exact ⟨j,b,by rw [d];exact dvd_mul_right ..⟩
  · filter_upwards [v] with i e
    obtain ⟨_,_,t,y,_,_,d⟩ := g i e
    refine ⟨t,y,?_⟩
    rw [d];exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right ..) (by decide : 2≠0)) _
  · filter_upwards [v] with i e
    obtain ⟨_,_,_,_,z,w,d⟩ := g i e
    refine ⟨z,w,?_⟩
    rw [d];exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left ..) (by decide : 2≠0)) _
  rw [sq,←N_mul,←N_mul,←N_mul]
  apply N_eq
  filter_upwards [v] with i e
  obtain ⟨_,_,_,_,_,_,d⟩ := g i e
  simpa only [sq,origin] using d

#print axioms bands
end
end SigmaBay
