import SigmaBankLookup

/-! A finite tuple of bounded natural observations algebraic over a pair cannot be linearly independent above the rank limit. -/

namespace SigmaBank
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaRewind (Series Center Middle)
variable {s : Series u N}
open SigmaTurning (Frame total)
open SigmaRigidPaths (Matches)
variable {h : ℕ} {L : Finset (ℕ → Frame)} {T Y : ℕ → ℕ} {K : ℕ → ℕ}
open SigmaLinear (Plane Family Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
open SigmaCertificates (Constraint)
variable {I J : Type} {z : ℕ → I → ℕ} {c₀ : I → ℕ → Prop} {d₀ : ℕ}
open SigmaShortRank (Robust robust promote)
open SigmaSharp (belongs)
variable {S : Set (U u)}

theorem columns (l : Tendsto N u atTop)
    (ma : variableAt u a∈small (rate_top l))
    (mq : variableAt u q∈small (rate_top l))
    (r : Robust l S k) (x : Fin (limit 2 k 5) → ℕ → ℕ)
    (j : ∀ t,variableAt u (x t)∈S)
    (h : ∀ t,variableAt u (x t)∈belongs l a q)
    (b : ∀ t,∀ᶠ i in u,x t i≤N i^5) :
    ¬ LinearIndependent (constants l) (fun t => variableAt u (x t)) := by
  intro g
  have y (t) := SigmaDouble.nat_small l (b t)
  let v (t) := Classical.choice (SigmaCertificates.chart ma mq (y t) (h t))
  obtain ⟨A,s,⟨D,d⟩,e⟩ := batch (z:=fun i j => x j i) v
  obtain ⟨p,m,C,w⟩ := prime l k e
  let f := fun i => (A i,p i)
  have t : ∀ᶠ i in u,Valid k C D (N i) (f i) :=
    w.mono fun i z => ⟨d i,z.1,z.2.1,z.2.2.1⟩
  let X := fun i j => (x j i:ℤ)
  have q₀ : ∀ᶠ i in u,Box (N i^5) (X i) ∧ GoodAt (f i).1 (f i).2 (X i) := by
    filter_upwards [w,eventually_all.mpr b] with i e s
    refine ⟨fun t => ?_,e.2.2.2⟩
    simp only [X,Int.abs_natCast,Int.ofNat_le]
    exact s t
  obtain ⟨c,z,u⟩ := lookup l k f (s.pair m) t X q₀
  apply u
  simp only [X,Int.cast_natCast]
  exact r.preserve j z (promote l y g)

#print axioms columns
end
end SigmaBank
