import SigmaTreeFinite
import SigmaTreeScore

/-! A guarded prefix of arbitrary length has a single listed continuation code. -/

namespace SigmaTree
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

open SigmaMinor (Bounded Rich cap)
open SigmaIndex (Mark Ratio Feasible Safe View)
open SigmaPad (Guard Anchor)
open SigmaForecast (Duo)
open SigmaProbes (lift sample form Relations tensor equation)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] {Z : I → U u}
variable {M : ℕ → Model I} {D : ℕ → ℕ → Duo I} {n : ℕ → ℕ}
variable {A Q : ℕ → ℕ → ℕ} {d k : ℕ}

def Guarded (u : Ultrafilter ℕ) (N : ℕ → ℕ) (D : ℕ → ℕ → Duo I) (n : ℕ → ℕ) :=
  ∀ p : ℕ,p.Prime → ∃ E : ℕ → I → ℚ,Small u N plain E ∧
    ∀ᶠ i in u,∀ j< n i,padicNorm p (form (D i j).2 (E i))=1

lemma Guarded.checks (h : Guarded u N D n) (k : ℕ) :
    ∃ C : ℕ → Code I k,Small u N plain C ∧ ∀ᶠ i in u, Checks (C i) (D i) (n i) := by
  have e (p : Fin (2^(2*k))) : ∃ E : ℕ → I → ℚ,Small u N plain E ∧
      ∀ᶠ i in u,p.val.Prime → ∀ j< n i,padicNorm p.val (form (D i j).2 (E i))=1 := by
    by_cases a : p.val.Prime
    · obtain ⟨E,t,b⟩ := h p a
      exact ⟨E,t,b.mono fun _ g _ => g⟩
    exact ⟨_,table u N plain (fun _ _ => 0),.of_forall fun _ c => (a c).elim⟩
  choose E t g using e
  exact ⟨fun i p => E p i,SigmaLookup.tuple t,eventually_all.mpr g⟩

theorem encode (l : Tendsto N u atTop) (b : ∀ᶠ i in u,(M i).box≤ N i^5)
    (t : Small u N plain M) (v : ∀ᶠ i in u,Path (M i) (D i) (n i))
    (h : Guarded u N D n) :
    Small u N plain (fun i => recordRow (M i) (D i) (n i)) := by
  apply SigmaCoarse.name
  intro k p
  let d := 5*Fintype.card I+1
  have y : 0< k*d := Nat.mul_pos p (Nat.succ_pos _)
  obtain ⟨C,r,m⟩ := h.checks (k*d)
  choose s a f using fun z : Model I × ℕ × Code I (k*d) => finite z.1 z.2.2 z.2.1 y
  choose g e using fun z => enumerate (s z)
  refine ⟨_,(t.pair ((score l b v).pair r)).map g,?_⟩
  filter_upwards [v,size l b,m] with i u₁ t₁ q
  let z := (M i,(M i).score (D i) (n i),C i)
  obtain ⟨j,j₁,w⟩ := e z _ (f z _ ⟨D i,n i,u₁,q,rfl,rfl⟩)
  refine ⟨j,?_,w⟩
  apply (Nat.pow_le_pow_iff_left (show d≠0 from (Nat.succ_pos _).ne')).mp
  rw [←pow_mul]
  exact (Nat.pow_le_pow_left j₁ _).trans ((a z).trans t₁)

#print axioms Guarded.checks
#print axioms encode
end
end SigmaTree
