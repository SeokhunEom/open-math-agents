import SigmaPlaceRing

/-! Division by a nonunit prime removes a numerator factor without enlarging the denominator. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}

lemma quot_dvd {p : ℕ} (hp : p.Prime) (s : ℚ)
    (m : ¬p.Coprime (s⁻¹).den) : (s/(p:ℚ)).den ∣ s.den := by
  have t : s ≠ 0 := by rintro rfl;simp at m
  rw [Rat.den_inv_of_ne_zero t,hp.coprime_iff_not_dvd,not_not] at m
  have d : (p:ℤ) ∣ s.num := by exact_mod_cast (Int.natCast_dvd.mpr m)
  obtain ⟨z,h⟩ := d
  have n : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have e : s/(p:ℚ)=(z:ℚ)*(s.den:ℚ)⁻¹ := by
    apply (div_eq_iff n).mpr
    conv_lhs => rw [←Rat.num_div_den s,h,Int.cast_mul,Int.cast_natCast]
    ring
  rw [e]
  simpa only [show (z:ℚ).den=1 by simp,one_mul,Rat.inv_natCast_den_of_pos s.den_pos]
    using Rat.mul_den_dvd (z:ℚ) (s.den:ℚ)⁻¹

lemma fall (p : ∀ᶠ i in u,(r i).Prime) (v : x⁻¹∉place u r) :
    ∀ᶠ i in u,((x/variableAt u r).rep i).den ∣ (x.rep i).den := by
  have b : ∀ᶠ i in u,¬(r i).Coprime ((x.rep i)⁻¹).den := by
    apply Ultrafilter.eventually_not.mpr
    intro t
    apply v
    rw [←mk_rep x,←mk_inv]
    exact (clear_mk _ _).mpr t
  have e : liftQ u (fun i => x.rep i / (r i:ℚ))=x/variableAt u r := by
    simp only [div_eq_mul_inv]
    change liftQ u (x.rep * (fun i => (r i:ℚ))⁻¹)=_
    rw [map_mul,mk_rep,mk_inv]
    rfl
  have g := eventually_rep_mk u (fun i => x.rep i / (r i:ℚ))
  rw [e] at g
  filter_upwards [g,b,p] with i a t j
  rw [a]
  exact quot_dvd j _ t

lemma no_inverse (p : ∀ᶠ i in u,(r i).Prime) : (variableAt u r)⁻¹∉place u r := by
  rw [variableAt,liftQ,←mk_inv]
  intro b
  obtain ⟨i,k,h⟩ := (p.and ((clear_mk _ _).mp b)).exists
  change (r i).Coprime ((r i:ℚ)⁻¹).den at h
  rw [Rat.inv_natCast_den_of_pos k.pos,k.coprime_iff_not_dvd] at h
  exact h (dvd_refl _)

#print axioms quot_dvd
#print axioms fall
#print axioms no_inverse
end
end SigmaPlace
