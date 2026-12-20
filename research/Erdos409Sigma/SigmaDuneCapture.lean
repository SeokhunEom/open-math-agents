import SigmaDuneFresh

/-! Positive credit for an integer of size below the sixth power forces algebraicity over the seed. -/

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

lemma Seed.setting (s : Seed l a) (p : ∀ᶠ i in u,0< q i) (b : ∀ᶠ i in u,q i< N i^6)
    (f : variableAt u q∉base l a) : Setting l a q := by
  refine ⟨s.pos,p,s.size,?_,s.spread q,?_⟩
  · filter_upwards [s.range,b] with i h g j
    cases j
    · exact g
    exact h
  apply SigmaTables.arbitrary (l:=l) (s.free f)
  intro j
  cases j
  · exact SigmaDouble.nat_small (k:=6) l (a:=q) (b.mono fun _ e => e.le)
  exact s.small

theorem Seed.capture (s : Seed l a) (p : ∀ᶠ i in u,0< q i) (b : ∀ᶠ i in u,q i< N i^6)
    (i : E≤ base l a) (h : 0<ε) (r : Credit l E (variableAt u q) ε) :
    variableAt u q∈base l a := by
  by_contra f
  exact (s.setting p b f).no_credit i h r

lemma Seed.closed (s : Seed l a) (p : ∀ᶠ i in u,0< q i) (b : ∀ᶠ i in u,q i< N i^6)
    (h : 0<ε) : ¬Credit l (base l a) (variableAt u q) ε := by
  rintro r
  have m := s.capture p b le_rfl h r
  obtain ⟨_,n,_,_,f,d,_⟩ := r
  exact n (d.symm.trans (f _ m))

#print axioms Seed.setting
#print axioms Seed.capture
#print axioms Seed.closed
end
end SigmaDune
