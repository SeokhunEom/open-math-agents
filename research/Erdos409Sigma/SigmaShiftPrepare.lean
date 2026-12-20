import SigmaShiftFree
import SigmaShiftExpress
import SigmaShiftWidth

/-! Bound every possible improvement in a bounded integer presentation. -/

namespace SigmaShift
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
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}
open SigmaMinor (Bounded)
open SigmaProbes (combine combine_mem compose)
variable {D : Option I → U u}

lemma enter (l : Tendsto N u atTop) (p : ℕ) [Fact p.Prime]
    (b : ∀ᶠ i in u,∃ m : ℤ,x.rep i=m) : x∈A p l := by
  apply (show Cheap p u N x.rep → x∈A p l from id)
  apply cheap l
  filter_upwards [b] with i c
  obtain ⟨m,e⟩ := c
  rw [e]
  exact padicNorm.of_int m

lemma prepare (v : LinearIndependent (Tables l) D)
    (b : ∀ᶠ i in u,Bounded (N i^5) (sample D i))
    (m : ∀ i,row Y i∈space l (D ∘ some))
    (w : LinearIndependent (K p l) (line Y)) :
    Nonempty (Plan (D none) Y (spanCost (Option I))) := by
  apply plan (enter l p (b.mono fun i g => by
    obtain ⟨d,_,e⟩ := g none
    exact ⟨d,e⟩)) w
  intro j f t
  obtain ⟨r,h,d,e⟩ := express m t
  have a := height p v b h (e.symm ▸ t.fit) none
  have z : liftQ u (fun i => ((p:ℚ)^j i)⁻¹)=r none := by
    rw [d,sh,←mk_inv];rfl
  filter_upwards [a,mk_eq_mk.mp ((mk_rep _).trans z.symm)] with i c y
  rw [y,SigmaCoarse.norm_inv,power,inv_inv,←Nat.cast_pow,←Nat.cast_pow,Nat.cast_le] at c
  exact c

#print axioms enter
#print axioms prepare
end
end SigmaShift
