import SigmaDuneSmall

/-! A normalized derivation on a smaller field agrees with the second partial derivative up to the prescribed scale. -/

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
open SigmaQuota (line lower enters stable Earns)
open SigmaTables (constantField)
open SigmaReef (Credit)
variable {E H : IntermediateField ℚ (U u)} {x y z : U u}
variable {D : Derivation ℚ (U u) (U u)}

lemma compare (ax : SigmaTables.axes P Q (pair u a q)) (i : E≤ base l a)
    (f : ∀ t∈E,D t=0) (d : D (variableAt u q)=variableAt u q)
    (n : variableAt u q≠0) (m : x∈SigmaQuota.line E (variableAt u q)) (nx : x≠0) :
    Q x=ld D x*x/variableAt u q := by
  have g : ∀ t∈E,rationalDer Q t=0 := fun t h =>
    SigmaQuota.fixed_line (E:=constantField l) (fun y w => Q.map_algebraMap ⟨y,w⟩)
      (show rationalDer Q (variableAt u a)=0 from ax.2.2.1) (i h)
  have h := SigmaQuota.normalized f g d n m
  have w : rationalDer Q (variableAt u q)=1 := ax.2.2.2
  change rationalDer Q x/x=ld D x*(rationalDer Q (variableAt u q)/variableAt u q) at h
  rw [w] at h
  change rationalDer Q x=_
  rw [(div_eq_iff nx).mp h]
  ring

#print axioms compare
end
end SigmaDune
