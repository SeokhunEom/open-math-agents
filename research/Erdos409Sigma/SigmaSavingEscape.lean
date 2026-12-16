import SigmaSavingIndependent

/-! Uniform escape from all bounded-degree relations would supply arbitrary numbers of independent rows over the parameters of the congruence. -/

namespace SigmaSaving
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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
variable {lvl : ℕ → ℕ} {s : ℕ → A → ℕ} {q a : ℕ → I → ℕ → ℕ}
variable {D : ℕ} {Q B : ℕ → ℕ} {c : ℕ → Fin m → ℕ}
open SigmaPaint (Sparse)
variable {T : ℕ → Type} [∀ n,Fintype (T n)] [∀ n,Nonempty (T n)]

lemma Pack.restrict {M Q B : ℕ} {c : Fin m → ℕ} {q a : I → ℕ → ℕ}
    (p : Pack D M Q B c q a) (f : A → I) : Pack D M Q B c (q ∘ f) (a ∘ f) :=
  ⟨p.pos,p.le,p.large,p.intercept,p.coef,fun i => p.row (f i),fun i => p.div (f i)⟩

theorem escape (dp : 0 < D) (l : ∀ n,n ≤ lvl n)
    (q a : ∀ n,T n → ℕ → ℕ)
    (e : ∀ n,Pack D (lvl n) (Q n) (B n) (c n) (q n) (a n))
    (sp : ∀ n,Sparse (fun i => entries m (q n i) (a n i)) n 2) : False := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have t : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have lm : Tendsto lvl u atTop := tendsto_atTop_mono l t
  obtain ⟨S,v,h⟩ := SigmaPick.subset (Z u (data Q B c))
  let s : ℕ → S → ℕ := fun n i => data Q B c n i
  let k := 2*D*(Fintype.card S+1)
  obtain ⟨f,g⟩ := SigmaPick.copies t s (fun n i => entries m (q n i) (a n i)) v sp k
  exact independent (s:=s) dp lm (fun n => (e n).restrict (fun i => f i n))
    (fun n i => (e n).params_bounds i) h (by rw [Fintype.card_fin]) g

#print axioms Pack.restrict
#print axioms escape
end
end SigmaSaving
