import SigmaHarborSmall
import SigmaHarborPackage
import SigmaHarborRestore

/-! All the positions are algebraic over a finite subfamily and one label of arbitrarily small exponent. -/

namespace SigmaHarbor
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {f : I → U u} {p : I → ℝ}
variable {C B : ℝ} {S : Set (U u)}
open SigmaLookup (Short lookup)
open SigmaTri (cl)
variable {L : ℕ → ℕ} {T : Set (U u)} {m : ℕ} {d : I → U u} {h : I → ℝ}

theorem Path.compact (a : Path l C S f p) (q : 0≤ C) (g : Fuel l S B) :
    Compact l S (cl (S ∪ Set.range f)) := by
  intro m
  have : Countable I := a.countable g
  obtain ⟨s,d,b,j,y⟩ := a.small q g
  obtain ⟨t,L,e,k,z⟩ := packed (h:=fun i => C*p i) l m
    (fun i => mul_nonneg q (a.nonneg i)) ((a.sum g).mul_left C) y
  let T := f '' (s ∪ t)
  have u₀ : T⊆(cl (S ∪ Set.range f) : Set (U u)) := by
    rintro _ ⟨i,_,rfl⟩
    exact le_acl _ (subset_adjoin ℚ _ (.inr ⟨i,rfl⟩))
  let E := cl (S ∪ T ∪ (lookup l L : Set (U u)))
  have r : S⊆(E : Set (U u)) :=
    fun _ p => le_acl _ (subset_adjoin ℚ _ (.inl (.inl p)))
  have c : E.acl=E := acl_acl _
  refine ⟨T,L,(b.union e).image f,u₀,k,?_⟩
  refine le_trans (acl_mono (adjoin_le_iff.mpr (Set.union_subset r ?_))) c.le
  apply Set.range_subset_iff.mpr
  refine restore (t:=s ∪ t) (d:=d) r c ?_ (fun i p => j i fun v => p (.inl v)) ?_
  · exact fun i p => le_acl _ (subset_adjoin ℚ _ (.inl (.inr ⟨i,p,rfl⟩)))
  intro i p
  exact le_acl _ (subset_adjoin ℚ _ (.inr (z i fun v => p (.inr v))))

#print axioms Path.compact
end
end SigmaHarbor
