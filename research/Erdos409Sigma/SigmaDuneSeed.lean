import SigmaDuneZero

/-! Broad positive integers of near-linear size are transcendental over the field of tables. -/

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

structure Seed (l : Tendsto N u atTop) (a : ℕ → ℕ) : Prop where
  pos : ∀ᶠ i in u,0< a i
  size : boundedHeight l (rate N) (variableAt u a)
  broad : Broad u N a

lemma Seed.range (s : Seed l a) : ∀ᶠ i in u,a i< N i^6 := by
  filter_upwards [SigmaTables.room s.pos s.size,l.eventually (eventually_gt_atTop 1)] with i b v
  exact ((show a i≤ a i^2 by nlinarith).trans b).trans_lt (Nat.pow_lt_pow_right v (by decide))

lemma Seed.small (s : Seed l a) : variableAt u a∈small (rate_top l) :=
  SigmaDouble.nat_small (k:=6) l (s.range.mono fun _ p => p.le)

lemma Seed.not_small (s : Seed l a) : ¬SigmaLookup.Small u N plain a := by
  intro e
  obtain ⟨V,m,p⟩ := e 2
  have w := s.broad 1 (fun n => V n ()) (m.mono fun n z => by rw [pow_one];exact z ())
  obtain ⟨i,b,h⟩ := (w.and p).exists
  exact b h

lemma Seed.transcendental (s : Seed l a) : Transcendental (constants l) (variableAt u a) := by
  intro e
  have m := inv_mem (SigmaTables.algebraic e)
  exact SigmaTables.exclude s.pos s.not_small l
    ((SigmaTables.ringAt l).algebraMap_mem ⟨_,m⟩)

#print axioms Seed.range
#print axioms Seed.small
#print axioms Seed.not_small
#print axioms Seed.transcendental
end
end SigmaDune
