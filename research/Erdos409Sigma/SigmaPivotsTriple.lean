import SigmaPivotsFunctional

/-! The derivative for three transitions uses all three output bases with multiplicity, even for repeated primes. -/

namespace SigmaPivots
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
open SigmaRank (nextVal)
variable {A I K : Type} [Field K] [CharZero K]
variable {s : A → K} {x y : I → K} {d : A ⊕ I → Derivation ℚ K K}
variable {a b c g q r z w : K} {L : IntermediateField ℚ K} {D : Derivation ℚ K K}

structure Triple (L : IntermediateField ℚ K) (q a r b z c w g : K) : Prop where
  m₀ : q ∈ L
  m₁ : r ∈ L
  m₂ : z ∈ L
  m₃ : w ∈ L
  n₁ : r ≠ 0
  n₂ : z ≠ 0
  n₃ : w ≠ 0
  e₀ : b*r^2=nextVal q a
  e₁ : c*z^2=nextVal r b
  e₂ : g*w^2=nextVal z c

lemma Triple.mem (f : Triple (Hull s) q a r b z c w g) (i : a ∈ Hull (Sum.elim s x)) :
    g ∈ Hull (Sum.elim s x) := by
  have l := subfield s x
  have j := next_member f.n₁ f.e₀ (l f.m₀) (l f.m₁) i
  have k := next_member f.n₂ f.e₁ (l f.m₁) (l f.m₂) j
  exact next_member f.n₃ f.e₂ (l f.m₂) (l f.m₃) k

lemma Triple.dual (f : Triple (Hull s) q a r b z c w g)
    (p : Coordinates (Sum.elim s x) d) (i j : I) (l : a=x j) :
    d (.inr i) g = if i=j then (tri q*tri r*tri z)/(r^2*z^2*w^2) else 0 := by
  have y := stationary p i (q:=q) f.m₀
  have k := stationary p i (q:=r) f.m₁
  have m := stationary p i (q:=z) f.m₂
  have n := stationary p i (q:=w) f.m₃
  have v : d (.inr i) (x j) = if i=j then 1 else 0 := by
    simpa only [Sum.elim_inr,Sum.inr.injEq] using p.dual (.inr i) (.inr j)
  rw [next_diff f.n₃ f.e₂ m n,next_diff f.n₂ f.e₁ k m,next_diff f.n₁ f.e₀ y k,l,v]
  split
  · simp only [div_eq_mul_inv,mul_inv]
    ring
  simp

#print axioms Triple.mem
#print axioms Triple.dual
end
end SigmaPivots
