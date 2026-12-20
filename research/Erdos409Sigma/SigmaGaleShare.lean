import SigmaGalePackets

/-! The modulus and residue can be included in the shared parameters over one common fiber. -/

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

abbrev shared (T : Set (U u)) (V m r : ℕ → ℕ) :=
  insert (N u (m ∘ V)) (insert (N u r) T)

lemma select (s : Seed l a) (h : T.Finite) (inc : T⊆constants l)
    (e : Cheap m) (p : ∀ i,r i≤ m (V i)) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Sample),Samples u v V (single a) (shared T V m r) t := by
  have y (w : ℕ → ℕ) : ∀ᶠ i in u,(N u w).rep i=(w i:ℚ) :=
    eventually_rep_mk _ _
  let Z := {i | (N u (m ∘ V)).rep i=(m (V i):ℚ) ∧ (N u r).rep i=(r i:ℚ)}
  have u₀ : Z∈u := Ultrafilter.mem_coe.mp ((y (m ∘ V)).and (y r))
  have k := SigmaDouble.small_labels l h inc
  have f : Packets u V (single a) (tags (shared T V m r)) := by
    apply packets s k e p u₀
    intro i u j v hn ht hr
    funext x
    rcases x with ⟨x,hx⟩
    change x.rep i=x.rep j
    rcases hx with rfl|rfl|g
    · rw [u.1,v.1,hn]
    · rw [u.2,v.2,hr]
    exact congrFun ht ⟨x,g⟩
  obtain ⟨v,t,b,g,d⟩ := selectRows f
  exact ⟨v,t,b,g,d⟩

#print axioms shared
#print axioms select
end
end SigmaGale
