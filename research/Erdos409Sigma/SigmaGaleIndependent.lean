import SigmaGaleShare

/-! Any prescribed number of copies can be made independent over a basis of the shared field. -/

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

abbrev maps (e : Samples u v V (single a) T t) (g : I → Choice t) :=
  fun i => pull (e.projects (g i))

abbrev axisAt (a : ℕ → ℕ) (v : Ultrafilter ℕ) (g : I → Choice t) :=
  fun i => N v (a ∘ index t (g i))

theorem Samples.independent [Finite A] (e : Samples u v V (single a) T t)
    (b : AlgebraicIndependent ℚ (Z v s)) (k : ℕ) :
    ∃ g : Fin k → Choice t,AlgebraicIndependent ℚ (Sum.elim (Z v s) (axisAt a v g)) := by
  obtain ⟨g,h⟩ := SigmaDouble.copiesAt e.growth s (fun n => single a ∘ witness (t n))
    b (fun n => (e.uniform n).sparse) k
  let p : A ⊕ Fin k → (Fin k × Fin 1) ⊕ A := Sum.elim Sum.inr fun i => .inl (i,0)
  have j : Function.Injective p := by
    rintro (i|i) (j|j) h <;> simp [p] at h ⊢ <;> exact h
  refine ⟨g,?_⟩
  convert! h.comp p j using 1
  funext z
  cases z <;> rfl

lemma Samples.bound (e : Samples u v V (single a) T t) (l : Tendsto V u atTop)
    (b : Seed l a) (g : I → Choice t) (i) : axisAt a v g i∈small (rate_top (e.top l)) := by
  apply SigmaDouble.nat_small (a:=a ∘ index t (g i)) (k:=6) (e.top l)
  filter_upwards [(e.projects (g i)).eventually b.range] with n z
  rw [←e.scale (g i)]
  exact z.le

#print axioms maps
#print axioms axisAt
#print axioms Samples.independent
#print axioms Samples.bound
end
end SigmaGale
