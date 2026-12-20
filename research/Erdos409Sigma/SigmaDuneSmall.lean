import SigmaDuneField

/-! All elements of the two-coordinate closure have polynomial height. -/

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

lemma line_small (b : ∀ t∈E,t∈small (rate_top l)) (m : x∈small (rate_top l))
    (e : y∈SigmaQuota.line E x) : y∈small (rate_top l) := by
  unfold SigmaQuota.line at e
  rw [adjoinSet,restrictScalars_adjoin] at e
  refine SigmaHarbor.bounded (l:=l) ?_ e
  rintro t (p|rfl)
  · exact b _ p
  exact m

lemma small_base (m : variableAt u a∈small (rate_top l))
    (e : y∈base l a) : y∈small (rate_top l) :=
  line_small (l:=l) (E:=constantField l) (fun _ p => (SigmaTables.mem_constants.mp p).1) m e

lemma Setting.polynomial (s : Setting l a q) (i : E≤ base l a)
    (m : y∈SigmaQuota.line E (variableAt u q)) : y∈small (rate_top l) := by
  have p := SigmaDouble.nat_small (k:=6) l (a:=a) (s.bound.mono fun _ r => (r true).le)
  have r := SigmaDouble.nat_small (k:=6) l (a:=q) (s.bound.mono fun _ v => (v false).le)
  exact line_small (l:=l) (fun _ h => small_base p (i h)) r m

#print axioms line_small
#print axioms small_base
#print axioms Setting.polynomial
end
end SigmaDune
