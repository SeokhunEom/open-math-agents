import SigmaDuneSeed

/-! Adjoining a new integer outside the algebraic closure of a seed gives two independent coordinates. -/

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

lemma Seed.free (s : Seed l a) (f : variableAt u q∉base l a) :
    AlgebraicIndependent (constants l) (pair u a q) := by
  let z := Sum.elim (fun _ : Unit => variableAt u a) (fun _ : Unit => variableAt u q)
  have i : AlgebraicIndependent (constants l) z := by
    apply ai_sum_iff.mpr
    rw [Set.range_const,algebraicIndependent_unique_type_iff,algebraicIndependent_unique_type_iff]
    exact ⟨s.transcendental,fun h => f (mem_acl.mpr h)⟩
  let e := fun b : Bool => if b then (Sum.inl () : Unit ⊕ Unit) else Sum.inr ()
  have inj : Function.Injective e := by intro b c;cases b <;> cases c <;> simp [e]
  convert! i.comp e inj using 1
  funext j
  cases j <;> rfl

lemma Seed.spread (s : Seed l a) (q : ℕ → ℕ) : Broad u N (input a q) := by
  intro k V b
  have h := s.broad k (fun n => (V n).image (fun x => x true)) (b.mono fun n r =>
    (Nat.pow_le_pow_left card_image_le _).trans r)
  filter_upwards [h] with i p r
  exact p (mem_image.mpr ⟨_,r,rfl⟩)

#print axioms Seed.free
#print axioms Seed.spread
end
end SigmaDune
