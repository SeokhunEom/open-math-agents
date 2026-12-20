import SigmaTrack2Box

/-! When the next base is algebraic at every offset all the pairs generate the same relative algebraic closure. -/

namespace SigmaTrack3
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
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open SigmaGenericPair (pair)
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaTables (ringAt)
variable {t : Track u N} {W : Submodule (constants l) (U u)}
variable {x y s Y : U u} {i : ℤ}

structure Track.Plane (t : Track u N) (l : Tendsto N u atTop) : Prop where
  ai : ∀ v,AlgebraicIndependent (constants l) (pair u (t.A v) (t.Q v))
  dep : ∀ v,¬t.free v l

abbrev Track.surface (t : Track u N) (v : ℤ) (l : Tendsto N u atTop) := belongs l (t.A v) (t.Q v)
abbrev Track.upper (t : Track u N) (v : ℤ) (l : Tendsto N u atTop) :=
  (adjoin (Tables l) (Set.range (pair u (t.A v) (t.Q v)))).acl

variable (g : t.Plane l)
include g

lemma Track.Plane.free (v : ℤ) :
    AlgebraicIndependent (Tables l) (pair u (t.A v) (t.Q v)) :=
  SigmaTripleStep.base_full (g.ai v) (t.step v)

lemma Track.Plane.exchange (v : ℤ) :
    t.surface (v+1) l=t.surface v l := by
  have m := SigmaTripleStep.dependent (g.ai v) (g.dep v)
  apply SigmaSurfaceRank.exchange (g.ai (v+1))
  intro i
  cases i
  · exact m
  exact SigmaSharp.out_mem (t.step v) (SigmaSharp.source_mem l _ _ true)
    (SigmaSharp.source_mem l _ _ false) m

lemma Track.Plane.same (v w : ℤ) (a : v ≤ w) : t.surface w l=t.surface v l := by
  have h (k : ℕ) : t.surface (v+k) l=t.surface v l := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,←add_assoc,g.exchange _,ih]
  simpa only [show v+((w-v).toNat : ℤ)=w by omega] using h (w-v).toNat

lemma Track.Plane.equal (v w : ℤ) : t.surface w l=t.surface v l := by
  rcases le_total v w with b|b
  · exact g.same v w b
  exact (g.same w v b).symm

lemma Track.Plane.inside (v w : ℤ) (j : Bool) :
    pair u (t.A w) (t.Q w) j∈t.surface v l := by
  rw [←g.equal v w]
  exact SigmaSharp.source_mem l _ _ j

lemma Track.Plane.common (v w : ℤ) :
    t.upper w l=t.upper v l :=
  SigmaSurfaceRank.exchange (g.free w) (fun i => SigmaFourthCap.enlarge (g.inside v w i))

#print axioms Track.Plane.free
#print axioms Track.Plane.exchange
#print axioms Track.Plane.same
#print axioms Track.Plane.equal
#print axioms Track.Plane.inside
#print axioms Track.Plane.common
end
end SigmaTrack3
