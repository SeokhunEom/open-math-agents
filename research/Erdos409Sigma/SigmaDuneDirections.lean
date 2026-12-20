import SigmaDuneParameters

/-! A two-coordinate family with a broad first coordinate admits no gain along the second axis. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)

open SigmaVolumeModel SigmaRelativeBudget SigmaVolumeTest
open SigmaDouble (lift Samples Sample index Choice column level shifted modulus offset slope
  Accounts source rationalDer carrier closureOf matches_pair Match)
open SigmaTables (Partial Surface constants input coords plain Broad)
open SigmaLookup (lookup)
open SigmaGenericPair (variableAt pair)
open SigmaCopies (pull pull_at)
open SigmaUltralog (Z)
variable {u v : Ultrafilter ℕ} {N a q w M : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {k K : ℕ} {t : ℕ → Sample}
variable {J I A : Type} {X Y : J → U u} {s : ℕ → A → ℕ} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {δ ε : ℝ}
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaOrbit (boundedHeight)
open SigmaIncline (Admits)
open SigmaRank (ld)

structure Setting (l : Tendsto N u atTop) (a q : ℕ → ℕ) : Prop where
  positive : ∀ᶠ i in u,0< a i
  nonzero : ∀ᶠ i in u,0< q i
  size : boundedHeight l (rate N) (variableAt u a)
  bound : ∀ᶠ i in u,∀ j,input a q i j< N i^6
  broad : Broad u N (input a q)
  independent : AlgebraicIndependent (lookup l plain) (pair u a q)

theorem Setting.directions [Fintype J] (s : Setting l a q)
    (ax : SigmaTables.axes P Q (pair u a q))
    (tx : ∀ j,IsAlgebraic (Surface l (pair u a q)) (X j))
    (nx : ∀ j,X j≠0) (ny : ∀ j,Y j≠0) (b : ∀ j,Y j∈small (rate_top l))
    (eq : ∀ j,Q (X j)=Y j*X j/variableAt u q)
    (p : 0<ε) (z : ∀ᶠ i in u,∃ t,ε*rate N i≤ t ∧ Admits X Y i t) : False := by
  have y := SigmaDouble.nat_small (k:=6) l (a:=q) (s.bound.mono fun _ r => (r false).le)
  obtain ⟨δ,j,k,K,c,o⟩ := offer l s.positive s.size s.nonzero y b ny p z
  obtain ⟨S,f,i,x⟩ := parameters tx
  have g := s.independent
  rw [←SigmaDouble.coords_pair] at g
  obtain ⟨v,t,h,d,e⟩ := SigmaDouble.selectRows g s.broad (SigmaDouble.small_labels l f i) s.bound c
  have w : Samples u v N a q S k K t := ⟨h,d,e⟩
  exact exclude w s.positive s.bound ax f i x nx ny eq j o

#print axioms Setting.directions
end
end SigmaDune
