import SigmaVolume3Combine

/-! Lift products and sum contributions over all rows. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

variable {F I A B : Type} [Field F] [Fintype I] [Fintype A]
open SigmaDouble (expense shared_price)

variable [Fintype B]
open SigmaDouble (lift liftprod)

theorem total {s : A → ℕ} (hs : ∀ j,0<s j)
    (f : I → B → Fin 3 → ℚ) (g : I → B → ℚ)
    (p : I → Place ℚ → ℝ) (r : I → ℝ)
    (nf : ∀ i t j,f i t j≠0) (ng : ∀ i t,g i t ≠ 0)
    (m : ∀ i,HasMean (p i) (r i))
    (h : ∀ i v,∃ t,p i v ≤ log (v.abv (g i t)) - penalty v (f i t))
    {L : ℝ} (b : ∀ sel : Place ℚ → I → B,∑ᶠ v : Place ℚ,v.weight *
      (log (v.abv (volume (fun j => (s j:ℚ)) g (sel v))) -
        penalty v (join (fun j => (s j:ℚ)) f (sel v))) ≤ L) :
    (∑ i,r i) - expense s ≤ L := by
  choose sel e using combine hs f g p ng h
  have n (t : I → B) (j) : join (fun j => (s j:ℚ)) f t j≠0 := by
    rcases j with j|⟨i,j⟩
    · exact Nat.cast_ne_zero.mpr (hs j).ne'
    exact nf i _ j
  have right : HasMean (fun v : Place ℚ =>
      log (v.abv (volume (fun j => (s j:ℚ)) g (sel v))) -
        penalty v (join (fun j => (s j:ℚ)) f (sel v)))
      (∑ᶠ v : Place ℚ,v.weight *
      (log (v.abv (volume (fun j => (s j:ℚ)) g (sel v))) -
        penalty v (join (fun j => (s j:ℚ)) f (sel v)))) :=
    ⟨(finiteSupport_log _ sel).sub (finiteSupport_penalty n sel),rfl⟩
  exact (((hasMean_sum (s:=univ) (f:=p) (m:=r) (fun i _ => m i)).sub
    (hasMean_arch (expense s))).le right e).trans (b sel)

omit [Fintype B] in
lemma liftvol (s : ℕ → A → ℚ) (g : ℕ → I → B → ℚ) (t : I → B) :
    volume (lift u s) (fun i t => liftQ u (fun n => g n i t)) t =
      liftQ u (fun n => volume (s n) (g n) t) := by
  unfold volume
  rw [liftprod,liftprod u (fun n i => g n i (t i))]
  rw [liftQ,←mk_inv,←map_mul]
  rfl

#print axioms total
#print axioms liftvol
end
end SigmaVolume3
