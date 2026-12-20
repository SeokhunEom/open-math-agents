import SigmaShiftLog

/-! A coarsened linear observation in a fixed box has a uniform polynomial coefficient bound. -/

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

open SigmaMinor (cap Bounded local_bound)

def spanCost (I : Type) [Fintype I] := 5*Fintype.card I+2

theorem height (p : ℕ) [Fact p.Prime] (v : LinearIndependent (Tables l) Z)
    (b : ∀ᶠ i in u,Bounded (N i^5) (sample Z i))
    (h : ∀ i,e i∈Tables l) (w : form e Z∈A p l)
    (z : I) :
    ∀ᶠ i in u,padicNorm p ((e z).rep i) ≤ (N i:ℚ)^spanCost I := by
  obtain ⟨r,t,g⟩ := diminish l (⟨_,w⟩:A p l)
  let d := sh u p r
  let f j := e j*d
  have a : form f Z=form e Z*d := by
    simp only [form,f,sum_mul]
    exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
  have g' : ∀ᶠ i in u,padicNorm p ((form f Z).rep i) ≤ 1 := a.symm ▸ g
  have y := local_bound p v ((SigmaRange.base u N).map (fun n => n^5)) b
    (e:=f) (fun j => mul_mem (h j) (tables l p (t.narrow))) g'
  have E : liftQ u (fun i => (e z).rep i*(p:ℚ)^r i) = f z := by
    unfold f d sh
    conv_rhs => rw [←mk_rep (e z),←map_mul]
    rfl
  filter_upwards [y,t 1,l.eventually (eventually_ge_atTop (Fintype.card I).factorial),
    mk_eq_mk.mp ((mk_rep _).trans E.symm)] with i e₁ d₁ y₁ E₁
  have m := e₁ z
  rw [E₁,padicNorm.mul,power,←div_eq_mul_inv,div_le_iff₀ (positive _ _)] at m
  apply m.trans
  rw [←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_pow,Nat.cast_le,SigmaMinor.cap,spanCost,pow_add,
    pow_two,mul_comm (Fintype.card I).factorial,pow_mul,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul y₁ (by simpa using d₁))

#print axioms height
end
end SigmaShift
