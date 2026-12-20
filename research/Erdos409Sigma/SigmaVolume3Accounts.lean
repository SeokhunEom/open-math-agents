import SigmaVolume3Projection

/-! Charge the two slopes, offset, modulus and named constants only once. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

open SigmaDouble (labels parameters nat_small along_map copiesAt)
variable {T : Set (U u)} {X : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample}

variable (e : Samples u v N a T k K t)

structure Accounts (e : Samples u v N a T k K t) (l : Tendsto N u atTop)
    (s : ℕ → A → ℕ) : Prop where
  ai : AlgebraicIndependent ℚ (Z v s)
  small : ∀ j,Z v s j∈small (rate_top (e.top l))
  pos : ∀ᶠ n in v,∀ j,0<s n j
  mod : variableAt v (modulus ∘ t)∈Hull (Z v s)
  off : variableAt v (offset ∘ t)∈Hull (Z v s)
  slope_mem : variableAt v (slope ∘ t)∈Hull (Z v s)
  turn_mem : variableAt v (turn ∘ t)∈Hull (Z v s)
  named : ∀ f : Choice t,∀ c∈T,pull (e.projects f) c∈Hull (Z v s)

include e
lemma Samples.accounts (l : Tendsto N u atTop) (f : T.Finite) (i : T ⊆ constants l) :
    ∃ (A : Type) (_ : Fintype A) (s : ℕ → A → ℕ),Accounts e l s := by
  let W := insert (variableAt v (modulus ∘ t)) (insert (variableAt v (offset ∘ t))
    (insert (variableAt v (slope ∘ t)) (insert (variableAt v (turn ∘ t)) (pull e.head '' T))))
  have wf : W.Finite := ((((f.image _).insert _).insert _).insert _).insert _
  have b (n) := ((e.uniform n).band 0).upper
  have sm : ∀ c∈W,c∈small (rate_top (e.top l)) := by
    rintro _ (rfl|rfl|rfl|rfl|⟨c,hc,rfl⟩)
    · apply nat_small (k:=1) (e.top l)
      exact .of_forall fun n => by rw [pow_one];exact b n
    · apply nat_small (k:=1) (e.top l)
      exact .of_forall fun n => by rw [pow_one];exact ((e.uniform n).off.le.trans (b n))
    · apply nat_small (k:=1) (e.top l)
      exact .of_forall fun n => by rw [pow_one];exact ((e.uniform n).small.le.trans (b n))
    · apply nat_small (k:=1) (e.top l)
      exact .of_forall fun n => by rw [pow_one];exact ((e.uniform n).short.le.trans (b n))
    exact along_map (l:=l) e.head (SigmaTables.mem_constants.mp (i hc)).1
  obtain ⟨A,f,s,w,p,r,q⟩ := parameters (l:=e.top l) wf sm
  refine ⟨A,f,s,w,p,r,q _ (Or.inl rfl),q _ (Or.inr (Or.inl rfl)),
    q _ (Or.inr (Or.inr (Or.inl rfl))),q _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),?_⟩
  intro j c hc
  rw [e.same j hc]
  exact q _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨c,hc,rfl⟩))))

#print axioms Samples.accounts
end
end SigmaVolume3
