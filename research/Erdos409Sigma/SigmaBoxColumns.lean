import SigmaBoxLookup

/-! Too many coordinates algebraic over a fixed tuple force a dependence over the table constants. -/

namespace SigmaBox
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaLinear (Plane Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
variable {R S : ℕ → ℕ → Prop} {d₀ : ℕ} {w : ℕ → I → ℕ} {c₀ : I → ℕ → Prop}
variable {g₀ : ℕ}
variable {S₀ : Set (U u)}

def Preserves (l : Tendsto N u atTop) (S : Set (U u)) (k : ℕ) :=
  ∀ {I J : Type} {c : ℕ → J} {x : I → U u},(∀ i,x i∈S) → Short k u N c →
    LinearIndependent (constants l) x → LinearIndependent (SigmaLookup.lookup l c) x

theorem columns (l : Tendsto N u atTop)
    (mz : ∀ j,variableAt u (z j)∈small (rate_top l))
    (r : Preserves l S₀ k) (x : Fin (limit d k 5) → ℕ → ℕ)
    (j : ∀ t,variableAt u (x t)∈S₀)
    (h : ∀ t,variableAt u (x t)∈(BasisField l z).acl)
    (b : ∀ t,∀ᶠ i in u,x t i≤ N i^5) :
    ¬ LinearIndependent (constants l) (fun t => variableAt u (x t)) := by
  intro g
  have y (t) := SigmaDouble.nat_small l (b t)
  let v (t) := Classical.choice (chart mz (y t) (h t))
  obtain ⟨A,s,⟨D,e₀⟩,e⟩ := batch (w:=fun i j => x j i) v
  obtain ⟨p,m,C,w⟩ := prime l d k e
  let f := fun i => (A i,p i)
  have t : ∀ᶠ i in u,Valid d k C D (N i) (f i) :=
    w.mono fun i z => ⟨e₀ i,z.1,z.2.1,z.2.2.1⟩
  let X := fun i j => (x j i:ℤ)
  have q₀ : ∀ᶠ i in u,Box (N i^5) (X i) ∧ GoodAt (f i).1 (f i).2 (X i) := by
    filter_upwards [w,eventually_all.mpr b] with i e s
    refine ⟨fun t => ?_,e.2.2.2⟩
    simp only [X,Int.abs_natCast,Int.ofNat_le]
    exact s t
  obtain ⟨c,z,u⟩ := lookup l k f (s.pair m) t X q₀
  apply u
  simp only [X,Int.cast_natCast]
  exact r j z g

#print axioms columns
end
end SigmaBox
