import SigmaSavingRemoval

/-! For arbitrary strict margin, logarithmically many moving hypersurfaces suffice up to a power-saving exceptional set. -/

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
open SigmaPaint (Sparse)
open SigmaSieveHash (Hashed)
variable {M K D n : ℕ}
open SigmaSieve (Chain)
open MvPolynomial
open SigmaPaint (point)
open SigmaPeel (Captures Covers)
variable {d L : ℕ}

def CoveredRows [Fintype I] (m M K d L : ℕ) (q a : I → ℕ → ℕ) : Prop :=
  ∃ (R : Finset I) (V : Finset (Equation m)),
    R.card^(K+1) < M^K ∧
    V.card ≤ L*(Nat.log 2 (Fintype.card I)+1) ∧
    (∀ p ∈ V,p ≠ 0 ∧ p ∈ restrictDegree _ ℚ d) ∧
    ∀ i,i ∈ R ∨ ∃ p ∈ V,aeval (point (entries m (q i) (a i))) p = 0

theorem covering (mp : 0 < m) (dp : 0 < D) :
    ∃ K d L : ℕ, 0 < K ∧ 0 < L ∧ ∀ᶠ M : ℕ in atTop,
      ∀ {I : Type} [Fintype I] (q a : I → ℕ → ℕ),
        (∀ i,Margin m D M (q i) (a i)) →
        Function.Injective (fun i => entries m (q i) (a i)) →
        CoveredRows m M K d L q a := by
  obtain ⟨K,d,L,k,t⟩ := concentration mp dp
  refine ⟨K,d,L+1,k,Nat.succ_pos _,?_⟩
  filter_upwards [t] with M f
  intro I inst q a e v
  obtain ⟨R,V,g,b,w⟩ := SigmaPeel.cover (Nat.succ_pos L) (removal q a e v f univ)
  rw [card_univ] at b
  exact ⟨R,V,lt_of_not_ge w,b,g.valid,fun i => g.cover i (mem_univ i)⟩

theorem quintic :
    ∃ K d L : ℕ, 0 < K ∧ 0 < L ∧ ∀ᶠ M : ℕ in atTop,
      ∀ {I : Type} [Fintype I] (q a : I → ℕ → ℕ),
        (∀ i,Chain M 4 (a i) (q i)) →
        Function.Injective (fun i => entries 4 (q i) (a i)) →
        CoveredRows 4 M K d L q a := by
  obtain ⟨K,d,L,k,l,t⟩ := covering (m:=4) (D:=1) (by decide) (by decide)
  refine ⟨K,d,L,k,l,?_⟩
  filter_upwards [t,eventually_ge_atTop 256] with M f h
  intro I inst q a e
  exact f q a (fun i => four h (e i))

#print axioms covering
#print axioms quintic
end
end SigmaSaving
