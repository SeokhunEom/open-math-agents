import SigmaPivotsPins

/-! Any family escaping common plane curves permits more independent rows than the denominator budget allows. -/

namespace SigmaPivots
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
open SigmaSieve (Chain)
open SigmaUltralog (N Z)
variable {T : ℕ → Type} [∀ n,Nonempty (T n)]
variable {lvl : ℕ → ℕ} {p : ℕ → Marks}

theorem avoidable (l : ∀ n,n ≤ lvl n) (s0 : ∀ n,Short (lvl n) (p n))
    (q a : ∀ n,T n → ℕ → ℕ) (w : ∀ n i,Chain (lvl n) 3 (a n i) (q n i))
    (e : ∀ n i,Pins (p n) (q n i))
    (sp : ∀ n,SigmaWide.Wide (fun i => point (q n i) (a n i)) n) : False := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have t : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have lm : Tendsto lvl u atTop := tendsto_atTop_mono l t
  obtain ⟨S,v,h⟩ := SigmaPick.subset (Z u p)
  let s : ℕ → S → ℕ := fun n i => p n i
  let k := 6*Fintype.card S+1
  obtain ⟨f,g⟩ := SigmaWide.copies t s (fun n i => point (q n i) (a n i)) v sp k
  have pos (n) : 0 < lvl n := by
    have b := (s0 n).bounds (false,0)
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0,zero_pow (by decide)] at b;omega
  apply dependent (s:=s) (q:=fun n i => q n (f i n)) (a:=fun n i => a n (f i n))
    lm pos (fun n i => w n (f i n)) (fun n i => (s0 n).bounds i) _
    (by rw [Fintype.card_fin]) (independent g)
  exact pins_mem p (fun n => (s0 n).first) h (fun n i => e n (f i n))

#print axioms avoidable
end
end SigmaPivots
