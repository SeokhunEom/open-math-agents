import SigmaHarborMove

/-! One short label contains every member of a summably bounded countable family apart from a finite subset. -/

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

omit [LinearOrder I] [WellFoundedLT I] in
lemma packed [Countable I] (l : Tendsto M u atTop) (m : ℕ) (a : ∀ i,0≤ h i)
    (s : Summable h) (g : ∀ i,∀ᶠ j in u,height ((d i).rep j)≤ h i*rate M j) :
    ∃ (t : Set I) (L : ℕ → ℕ),t.Finite ∧ Short (m+1) u M L ∧ ∀ i,i∉t → d i∈lookup l L := by
  cases finite_or_infinite I with
  | inl fin =>
    refine ⟨Set.univ,fun _ => 0,Set.finite_univ,?_,fun i k => (k (Set.mem_univ i)).elim⟩
    refine ⟨fun _ => {0},?_,.of_forall fun _ => Finset.mem_singleton_self _⟩
    exact (eventually_ge_atTop 1).mono fun _ e => by simpa using e
  | inr inf =>
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α:=ℕ) (β:=I)
    obtain ⟨k,y⟩ := SigmaParcel.tail (c:=d ∘ e) l (fun i => a (e i)) (s.comp_injective e.injective)
      (fun i => g (e i)) (show 0<1/((m:ℝ)+1) by positivity)
    obtain ⟨L,b,z⟩ := SigmaSequence.label l y
    refine ⟨e '' Set.Iio k,L,(Set.finite_Iio k).image e,b,?_⟩
    intro i f
    obtain ⟨j,rfl⟩ := e.surjective i
    have t : k≤ j := le_of_not_gt fun v => f ⟨j,v,rfl⟩
    simpa only [Function.comp_apply,Nat.sub_add_cancel t] using z (j-k)

#print axioms packed
end
end SigmaHarbor
