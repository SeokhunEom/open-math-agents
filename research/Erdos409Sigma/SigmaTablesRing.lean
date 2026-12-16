import SigmaTablesAllowed

/-! In the algebra with listed denominators a positive integer off all small tables has no inverse. -/

namespace SigmaTables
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
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u} {I J R S : Type} {k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

lemma allowed_mk {v : ℕ → ℚ} :
    allowed u N (liftQ u v) ↔ listed u N (fun i => (v i).den) := by
  have e : (fun i => ((liftQ u v).rep i).den) =ᶠ[u] (fun i => (v i).den) :=
    (eventually_rep_mk u v).mono fun _ h => congrArg Rat.den h
  exact ⟨fun h => listed.congr h e,fun h => h.congr e.symm⟩

def ringAt (l : Tendsto N u atTop) : Subalgebra (constants l) (U u) where
  carrier := {x | allowed u N x}
  algebraMap_mem' := fun x => fixed x.2
  mul_mem' := by
    intro a b ha hb
    change allowed u N (a*b)
    rw [←mk_rep a,←mk_rep b,←map_mul]
    exact allowed_mk.mpr ((listed.mul ha hb).dvd
      (.of_forall fun _ => Rat.mul_den_dvd ..) (.of_forall fun _ =>
        Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)))
  add_mem' := by
    intro a b ha hb
    change allowed u N (a+b)
    rw [←mk_rep a,←mk_rep b,←map_add]
    exact allowed_mk.mpr ((listed.mul ha hb).dvd
      (.of_forall fun _ => Rat.add_den_dvd ..) (.of_forall fun _ =>
        Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)))

lemma includes (h : x ∈ regular l) : x∈ringAt l := ordinary h

lemma exclude (p : ∀ᶠ i in u,0<q i) (h : ¬ Small u N plain q) (l : Tendsto N u atTop) :
    (variableAt u q)⁻¹∉ringAt l := by
  intro e
  change allowed u N (variableAt u q)⁻¹ at e
  rw [variableAt,liftQ,←mk_inv] at e
  apply h
  refine (allowed_mk.mp e).1.congr ?_
  filter_upwards [p] with i pi
  exact Rat.inv_natCast_den_of_pos pi

#print axioms allowed_mk
#print axioms includes
#print axioms exclude
end
end SigmaTables
