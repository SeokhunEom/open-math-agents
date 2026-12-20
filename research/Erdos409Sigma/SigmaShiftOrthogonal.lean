import SigmaShiftMax

/-! A combination supported on orthogonal rows has integral coefficients. -/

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

theorem orthogonal (v : LinearIndependent (K p l) (line Y))
    (c : ∀ i,e i∈Tables l) (s : form e (row Y)∈A p l) :
    ∀ i,e i∈A p l := by
  by_cases b : e=0
  · simp [b]
  obtain ⟨j,h,g⟩ := pivot p l e b
  by_cases t : e j∈A p l
  · intro i
    exact (div_mul_cancel₀ (e i) h) ▸ mul_mem (g i) t
  have a := (A p l).mem_or_inv_mem (e j) |>.resolve_left t
  let V : A p l := ⟨_,a⟩
  have q : res p l V=0 := by
    by_contra w
    have f := ((nonzero V).mp w).2
    change ((e j)⁻¹)⁻¹∈A p l at f
    rw [inv_inv] at f
    exact t f
  let W : A p l := ⟨_,s⟩
  have n : (W*V).val=form (fun i => e i/e j) (row Y) := by
    change form e (row Y)*(e j)⁻¹=_
    simp only [form,sum_mul,div_eq_mul_inv]
    exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
  have w := singular v (e:=fun i => e i/e j) (fun i => div_mem (c i) (c j)) g (W*V) n
    (by rw [map_mul,q,mul_zero]) j
  rw [show (⟨e j/e j,g j⟩ : A p l)=1 from Subtype.ext (div_self h),map_one] at w
  exact (one_ne_zero w).elim

#print axioms orthogonal
end
end SigmaShift
