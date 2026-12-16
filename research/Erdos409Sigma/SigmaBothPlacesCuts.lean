import SigmaBothPlacesRow

/-! Exclude simultaneous linear relations in the monomial columns. -/

namespace SigmaBothPlaces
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
open SigmaPlace
open Polynomial
open SigmaLogarithm (tangentAt)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
variable {F : IntermediateField (constants l) (U u)} {h₀ h₁ h₂ : Polynomial F}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
variable {I : Type} [Fintype I]

def rowAux (v : Bool → ℕ → ℚ) (s : ℕ → ℚ) (j : Index d) :=
  s^j.1.val*j.2.val.prod (fun b n => v b ^ n)

def entry (a q r d : ℕ) :=
  row (fun b => if b then (a:ℚ) else (q:ℚ)) (r:ℚ) d

lemma lift_entry (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) (j : Index d) :
    liftQ u (fun i => entry (a i) (q i) (r i) d j) =
      row (pair u a q) (variableAt u r) d j := by
  let v := fun (b : Bool) i => if b then (a i:ℚ) else (q i:ℚ)
  let s := fun i => (r i:ℚ)
  have e : ∀ b,liftQ u (v b)=pair u a q b := by intro b;cases b <;> rfl
  suffices h : (fun i => entry (a i) (q i) (r i) d j) = rowAux v s j from by
    rw [h]
    simp only [rowAux,map_mul,Finsupp.prod,map_prod,map_pow,e]
    rfl
  funext i
  simp only [entry,row,three,SigmaPlace.mon,rowAux,Pi.mul_apply,
    Finsupp.prod,Finset.prod_apply,Pi.pow_apply,v,s]

def cut (d : ℕ) (c : Index d → ℚ) (a q r : ℕ) :=
  c≠0 ∧ ∑ t,c t*entry a q r d t=0

theorem avoid_cut (l : Tendsto N u atTop) (s : ∀ᶠ i in u,region (N i) (A i) (R i))
    (v : Broad u N (start R A 0)) {c : ℕ → Index d → ℚ} (b : Small u N plain c) :
    ¬∀ᶠ i in u,cut d (c i) (A i 0) (R i 0) (R i 1) := by
  intro h
  have g := full_row l s v d
  have e : row (pair u (atIndex A 0) (atIndex R 0)) (variableAt u (atIndex R 1)) d =
      fun t => liftQ u (fun i => entry (A i 0) (R i 0) (R i 1) d t) :=
    funext fun j => (lift_entry u (atIndex A 0) (atIndex R 0) (atIndex R 1) j).symm
  rw [e] at g
  have t := nonvanishing g b (h.mono fun _ a => a.1)
  obtain ⟨i,p,q⟩ := (t.and h).exists
  exact p q.2

theorem cuts (d : ℕ) : sparse (fun _ => cut d) :=
  sparse_of_avoid fun l s v b => avoid_cut l s v b

#print axioms lift_entry
#print axioms avoid_cut
#print axioms cuts
end
end SigmaBothPlaces
