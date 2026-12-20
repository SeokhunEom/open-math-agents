import SigmaSpinBand
import SigmaLocalizationDrop
import SigmaPlaceOrders

/-! Any ring of integral test values admits a residue homomorphism detecting exactly one factor of the chosen prime. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog SigmaVojta
open scoped Classical
open SigmaPlace
open SigmaGenericPair (variableAt)
open SigmaLookup (rate rate_top)
open SigmaLocalization (weight drop weigh valuation)
open Real (log)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {m n : ℕ} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}

lemma reduce_at (p : ∀ᶠ i in u,(y i).Prime) {K : Type} [CommRing K]
    (f : K →+* U u) (h : ∀ x, f x∈place u y) :
    ∃ R : Type, ∃ _ : Field R, ∃ φ : K →+* R,
      ∀ x, φ x=0 ↔ f x/variableAt u y∈place u y := by
  let A := place u y
  let t : A := ⟨variableAt u y,nat_place u y y⟩
  have b : ¬IsUnit t := by
    intro e
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp e
    have m : variableAt u y*z.val=1 := congrArg Subtype.val hz
    exact no_inverse p ((inv_eq_of_mul_eq_one_right m).symm ▸ z.property)
  obtain ⟨I,w,i⟩ := Ideal.exists_le_maximal (Ideal.span {t})
    (mt Ideal.span_singleton_eq_top.mp b)
  have m : t∈I := i (Ideal.subset_span (Set.mem_singleton _))
  let H := Ideal.Quotient.field I
  let g := f.codRestrict A h
  refine ⟨A ⧸ I,H,(Ideal.Quotient.mk I).comp g,?_⟩
  intro x
  change Ideal.Quotient.mk I (g x)=0 ↔ _
  constructor
  · intro j
    by_cases a : f x=0
    · rw [a,zero_div]; exact zero_mem _
    apply fall_mem p _ (h x)
    intro e
    let v : A := ⟨(f x)⁻¹,e⟩
    have o : g x*v=1 := Subtype.ext (mul_inv_cancel₀ a)
    exact one_ne_zero (α:=A ⧸ I) (by rw [←map_one (Ideal.Quotient.mk I),←o,map_mul,j,zero_mul])
  · intro k
    let v : A := ⟨f x/variableAt u y,k⟩
    have o : g x=t*v := Subtype.ext (mul_div_cancel₀ _ (prime_nz p)).symm
    rw [o,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr m,zero_mul]

#print axioms reduce_at
end
end SigmaSpin
