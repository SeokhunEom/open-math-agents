import SigmaBridgeObstruction

/-! Choose enough independent rows over the parameters to exhaust the fixed expense. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
open SigmaSaving (Params params data shift_back lift_affine)
open SigmaUltralog (N_add N_mul N_ne)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {x : ℕ → I → Path} {s : ℕ → A → ℕ}
variable {lvl Q B : ℕ → ℕ} {c : ℕ → Fin 2 → ℕ}
open SigmaPaint (Sparse)
open SigmaSieveHash (Hashed)
variable {T : ℕ → Type} [∀ n,Fintype (T n)] [∀ n,Nonempty (T n)]
variable {n M K : ℕ}

theorem escape (l : ∀ n,n ≤ lvl n)
    (x : ∀ n,T n → Path)
    (e : ∀ n,Pack (lvl n) (Q n) (B n) (c n) (x n))
    (sp : ∀ n,Sparse (fun i => entry (x n i)) n 2) : False := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have t : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have lm : Tendsto lvl u atTop := tendsto_atTop_mono l t
  obtain ⟨S,v,h⟩ := SigmaPick.subset (Z u (data Q B c))
  let s : ℕ → S → ℕ := fun n i => data Q B c n i
  let k := 4*(Fintype.card S+1)
  obtain ⟨f,g⟩ := SigmaPick.copies t s (fun n i => entry (x n i)) v sp k
  exact obstruction (s:=s) (fun n => (e n).restrict (fun i => f i n)) lm
    (fun n i => (e n).bounds i) h (by rw [Fintype.card_fin]) g

#print axioms escape
end
end SigmaBridge
