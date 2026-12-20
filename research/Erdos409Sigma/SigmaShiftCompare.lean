import SigmaShiftOrthogonal
import SigmaShiftPowers

/-! Any two admissible residuals give nearby coefficient rows after rescaling. -/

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

def cost (x : U u) (Y : I → A p l) (j : ℕ → ℕ) (f : I → U u) :=
  x/sh u p j + form f (row Y)

structure Good (x : U u) (Y : I → A p l) (j : ℕ → ℕ) (f : I → U u) : Prop where
  low : Dash u N j
  known : ∀ i,f i∈Tables l
  fit : cost x Y j f∈A p l

lemma initial (h : x∈A p l) (Y : I → A p l) : Good x Y 0 0 := by
  refine ⟨SigmaRange.const l 0,fun _ => zero_mem _,?_⟩
  have t : sh u p 0=1 := by simp [sh,←Pi.one_def]
  simpa [cost,t,form] using h

lemma pairedRows (v : LinearIndependent (K p l) (line Y))
    (a : Good x Y j f) (b : Good x Y k g) (i : I) :
    sh u p (j-k)*(f i-sh u p k/sh u p j*g i)∈A p l := by
  let s := sh u p (j-k)
  let w := sh u p k/sh u p j
  let e i := s*(f i-w*g i)
  have m (i) : e i∈Tables l :=
    mul_mem (tables l _ (a.low.mono (.of_forall fun _ => Nat.sub_le _ _)))
      (sub_mem (a.known i) (mul_mem (div_mem (tables l p b.low) (tables l p a.low)) (b.known i)))
  apply orthogonal v m _ i
  have h : form e (row Y)=s*cost x Y j f-(s*w)*cost x Y k g := by
    have t : form e (row Y)=s*(form f (row Y)-w*form g (row Y)) := by
      simp only [form,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      unfold e
      ring
    rw [t,cost,cost,mul_assoc s w,mul_add w]
    have y : w*(x/sh u p k)=x/sh u p j := by
      unfold w
      field_simp [sh_ne]
    rw [y]
    ring
  rw [h]
  exact sub_mem (mul_mem (bounded l p _) a.fit) (mul_mem (ratio l p _ _) b.fit)

#print axioms initial
#print axioms pairedRows
end
end SigmaShift
