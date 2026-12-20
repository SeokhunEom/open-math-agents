import SigmaDuneScores

/-! Height control for all independent coordinates after selection. -/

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

lemma small_source (p : Accounts e l s)
    (h : ∀ᶠ n in u,∀ j,input a q n j< N n^6) (g : I → Choice t) :
    ∀ j,source v s (column g a) (column g q) j∈small (rate_top (e.top l)) := by
  rintro (j|⟨i,j⟩)
  · exact p.small _
  have z := (e.projects (g i)).eventually h
  fin_cases j
  · apply SigmaDouble.nat_small (k:=6) (e.top l) (a:=a ∘ index t (g i))
    filter_upwards [z] with n u'
    rw [←e.scale (g i)]
    exact (u' true).le
  apply SigmaDouble.nat_small (k:=6) (e.top l) (a:=q ∘ index t (g i))
  filter_upwards [z] with n u'
  rw [←e.scale (g i)]
  exact (u' false).le

#print axioms small_source
end
end SigmaDune
