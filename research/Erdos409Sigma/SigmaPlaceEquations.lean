import SigmaPlaceSparse

/-! Arbitrary rational coefficients are permitted, including when both polynomials vanish at the input. -/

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
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open SigmaTables (exps coords)
open MvPolynomial
variable {I : Type} [Fintype I]

abbrev Equation := Bool → MvPolynomial Bool ℚ

def toVector (d : ℕ) (p : Equation) (i : Index d) := (p i.1).coeff i.2.val

def root (d : ℕ) (p : Equation) (a q r : ℕ) :=
  let x : Bool → ℚ := fun b => if b then a else q
  p≠0 ∧ (∀ b,p b∈restrictDegree Bool ℚ d) ∧
    (r:ℚ)*aeval x (p true)+aeval x (p false)=0

lemma relation {p : Equation} {a q r : ℕ} (h : root d p a q r) :
    cut d (toVector d p) a q r := by
  let x : Bool → ℚ := fun b => if b then a else q
  refine ⟨?_,?_⟩
  · intro z
    apply h.1
    funext b
    by_contra n
    obtain ⟨i,w,t⟩ := SigmaTables.witness (h.2.1 b) n
    exact t (congrFun z (b,⟨i,w⟩))
  have e (b) : (∑ j : Powers d,(p b).coeff j.val * mon x j) = aeval x (p b) := by
    rw [←SigmaTables.expansion (h.2.1 b) x]
    exact sum_attach _ (fun i => (p b).coeff i * i.prod (fun t n => x t ^ n))
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have y := h.2.2
  rw [←e true,←e false,Finset.mul_sum] at y
  simpa only [toVector,entry,row,liftFamily,↓reduceIte,Bool.false_eq_true,one_mul,
    mul_left_comm (r:ℚ),x] using y

theorem equations (d : ℕ) : sparse (fun _ => root d) := by
  obtain ⟨k,p,t⟩ := cuts d
  refine ⟨k,p,?_⟩
  filter_upwards [t] with n h
  intro V w
  obtain ⟨E,c,e⟩ := h (V.image (toVector d)) ((Nat.pow_le_pow_left card_image_le _).trans w)
  refine ⟨E,c,?_⟩
  rintro a q s ⟨F,y,b⟩
  exact e a q s ⟨_,mem_image_of_mem _ y,relation b⟩

#print axioms relation
#print axioms equations
end
end SigmaPlace
