import SigmaPlaceFall

/-! Table denominators miss a prime which is not itself a table entry. -/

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

lemma fall_mem (p : ∀ᶠ i in u,(r i).Prime) (v : x⁻¹∉place u r) (h : x∈place u r) :
    x/variableAt u r ∈ place u r := by
  apply mem_place.mpr
  filter_upwards [fall p v,mem_place.mp h] with i t z using z.of_dvd_right t

lemma fall_table (p : ∀ᶠ i in u,(r i).Prime) (v : x⁻¹∉place u r) (h : x∈ringAt l) :
    x/variableAt u r ∈ ringAt l :=
  SigmaTables.listed.dvd h (fall p v) (.of_forall fun _ => Rat.den_pos _)

lemma table_mem (p : ∀ᶠ i in u,(r i).Prime) (d : ¬Small u N plain r) (h : x∈ringAt l) :
    x∈place u r := by
  apply mem_place.mpr
  by_contra v
  have g : ∀ᶠ i in u,r i ∣ (x.rep i).den := by
    filter_upwards [p,Ultrafilter.eventually_not.mpr v] with i a b
    rwa [a.coprime_iff_not_dvd,not_not] at b
  exact d (SigmaTables.listed.dvd h g (.of_forall fun _ => Rat.den_pos _)).1

lemma nat_inverse (p : ∀ᶠ i in u,(r i).Coprime (m i)) (h : ∀ᶠ i in u,0 < m i) :
    (variableAt u m)⁻¹∈place u r := by
  rw [variableAt,liftQ,←mk_inv]
  apply (clear_mk _ _).mpr
  filter_upwards [p,h] with i k t
  change (r i).Coprime ((m i:ℚ)⁻¹).den
  rwa [Rat.inv_natCast_den_of_pos t]

lemma prime_nz (p : ∀ᶠ i in u,(r i).Prime) : variableAt u r≠0 :=
  mk_ne_zero.mpr (p.mono fun _ h => Nat.cast_ne_zero.mpr h.ne_zero)

#print axioms fall_mem
#print axioms fall_table
#print axioms table_mem
#print axioms nat_inverse
#print axioms prime_nz
end
end SigmaPlace
