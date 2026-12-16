import SigmaPeelLog

/-! Pass the positive-proportion result to every subfamily without changing the degree or the exponent in the threshold. -/

namespace SigmaSaving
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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
open SigmaPaint (Sparse)
open SigmaSieveHash (Hashed)
variable {M K D n : ℕ}
open SigmaSieve (Chain)
open MvPolynomial
open SigmaPaint (point)
open SigmaPeel (Captures Covers)
variable {d L : ℕ}

abbrev Equation (m : ℕ) := MvPolynomial (Option (Fin m)) ℚ
def valid (m d : ℕ) (p : Equation m) := p ≠ 0 ∧ p ∈ restrictDegree _ ℚ d
def hits (m : ℕ) (q a : I → ℕ → ℕ) (p : Equation m) (i : I) :=
  aeval (point (entries m (q i) (a i))) p = 0

lemma filter_restrict (S : Finset I) (f : I → Prop) :
    (univ.filter (fun i : ↥S => f i)).card ≤ (S.filter f).card := by
  rw [← card_image_of_injective _ (show Function.Injective (@Subtype.val I (· ∈ S))
    from Subtype.val_injective)]
  apply card_le_card
  intro i v
  obtain ⟨x,e,rfl⟩ := mem_image.mp v
  exact mem_filter.mpr ⟨x.property,(mem_filter.mp e).2⟩

lemma removal (q a : I → ℕ → ℕ)
    (e : ∀ i,Margin m D M (q i) (a i))
    (v : Function.Injective (fun i => entries m (q i) (a i)))
    (h : ∀ {J : Type} [Fintype J] (q' a' : J → ℕ → ℕ), (∀ i,Margin m D M (q' i) (a' i)) →
      Function.Injective (fun i => entries m (q' i) (a' i)) →
      M^K ≤ (Fintype.card J)^(K+1) →
      ¬ SigmaPaint.Sparse (fun i => entries m (q' i) (a' i)) d L)
    (S : Finset I) :
    Captures (fun T => M^K ≤ T.card^(K+1)) (valid m d) (hits m q a) (L+1) S := by
  intro T _ t
  have j : Function.Injective (fun i : ↥T => entries m (q i) (a i)) :=
    v.comp Subtype.val_injective
  obtain ⟨p,k,u,w⟩ := capture (h (J:=↥T) (fun i => q i.val) (fun i => a i.val)
    (fun i => e i.val) j (by simpa only [Fintype.card_coe] using t))
  rw [Fintype.card_coe] at w
  refine ⟨p,⟨k,u⟩,w.trans_le (Nat.mul_le_mul (Nat.le_succ _) ?_)⟩
  apply le_trans _ (filter_restrict T (hits m q a p))
  apply card_le_card
  intro i t
  exact mem_filter.mpr ⟨mem_univ i,(mem_filter.mp t).2⟩

#print axioms filter_restrict
#print axioms removal
end
end SigmaSaving
