import SigmaOrderedSubpower

/-! A degree bound for a nonzero equation on a single coordinate bounds the number of distinct integer inputs. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial

lemma small_fibre {d : ℕ} {f : MvPolynomial (Fin 1) ℚ}
    (w : f ≠ 0) (l : f.totalDegree ≤ d)
    (S : Finset ℕ) (r : ∀ x ∈ S,eval (fun _ => (x:ℚ)) f = 0) :
    S.card ≤ d := by
  let p := uniqueAlgEquiv ℚ (Fin 1) f
  have n : p ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv ℚ (Fin 1)).injective).mpr w
  have u : p.natDegree ≤ f.totalDegree := by
    have k : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr n
    unfold p at k
    rw [coeff_uniqueAlgEquiv] at k
    have v := degreeOf_le_iff.mp (degreeOf_le_totalDegree f default) _ (mem_support_iff.mpr k)
    simpa only [Finsupp.single_eq_same] using v
  have b : S.image (fun x : ℕ => (x:ℚ)) ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨y,z,rfl⟩ := mem_image.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots n).mpr
    change p.eval₂ (RingHom.id ℚ) (y:ℚ) = 0
    unfold p
    rw [eval₂_const_uniqueAlgEquiv]
    exact r y z
  rw [←card_image_of_injective S (show Function.Injective (fun x : ℕ => (x:ℚ))
    from Nat.cast_injective)]
  exact (card_le_card b).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (u.trans l)))

#print axioms small_fibre
end
end SigmaOrdered
