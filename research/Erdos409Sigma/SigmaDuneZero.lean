import SigmaDuneCompare

/-! A broad first coordinate rules out positive credit for any fresh second coordinate of controlled size. -/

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

theorem Setting.no_earns (s : Setting l a q) (i : E≤ base l a)
    (f : ∀ t∈E,D t=0) (d : D (variableAt u q)=variableAt u q)
    (p : 0<ε) (w : Earns N (SigmaQuota.line E (variableAt u q)) D ε) : False := by
  have ai : AlgebraicIndependent (SigmaTables.localField l plain) (pair u a q) := s.independent
  obtain ⟨P,Q,ax,_⟩ := SigmaTables.axes_exist
    (ai.restrictScalars (algebraMap (constants l) (SigmaTables.localField l plain)).injective)
  obtain ⟨X,b,n,m,h⟩ := w
  have r : variableAt u q≠0 := mk_ne_zero.mpr (s.nonzero.mono fun _ g => Nat.cast_ne_zero.mpr g.ne')
  refine s.directions ax (X:=X) (Y:=fun j => ld D (X j))
    (fun j => surface i (b j)) n m ?_ (fun j => compare ax i f d r (b j) (n j)) p h
  exact fun j => s.polynomial i (div_mem (stable f d (b j)) (b j))

theorem Setting.no_credit (s : Setting l a q) (i : E≤ base l a) (p : 0<ε) :
    ¬Credit l E (variableAt u q) ε := by
  rintro ⟨_,_,_,D,f,d,h⟩
  exact s.no_earns i f d p h

#print axioms Setting.no_earns
#print axioms Setting.no_credit
end
end SigmaDune
