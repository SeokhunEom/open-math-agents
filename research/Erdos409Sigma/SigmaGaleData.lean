import SigmaGaleAxis

/-! The function to be differentiated requires only finitely many fixed parameters. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}
open SigmaExcess (excess earn earn_mean)
variable {M : ℕ → ℕ}

lemma finite (y : Y∈base l a) :
    ∃ T : Set (U u),T.Finite ∧ T⊆constants l ∧ Y∈closureOf (insert (N u a) T) := by
  unfold base SigmaQuota.line at y
  rw [adjoinSet,restrictScalars_adjoin] at y
  obtain ⟨A,v,i,p⟩ := SigmaBracketBound.finite_mem (mem_acl.mp y)
  let T := A ∩ (constants l : Set (U u))
  have b : A ⊆ insert (N u a) T := by
    intro x e
    rcases i e with k|rfl
    · exact Or.inr ⟨e,k⟩
    exact Or.inl rfl
  exact ⟨T,v.inter_of_left _,Set.inter_subset_right,
    acl_mono (adjoin.mono ℚ _ _ b) (mem_acl.mpr p)⟩

lemma equation (u : Ultrafilter ℕ) (m a : ℕ → ℕ) (p : ∀ i,0< m i) :
    N u m*N u (fun i => next (m i) (a i))=N u a+N u (fun i => gap (m i) (a i)) := by
  rw [←N_mul,←N_add]
  exact N_eq (.of_forall fun i => shifted _ _ (p i))

#print axioms finite
#print axioms equation
end
end SigmaGale
