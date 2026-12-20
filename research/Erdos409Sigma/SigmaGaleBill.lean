import SigmaGaleIndependent

/-! The total cost of finitely many shared entries stays bounded on the logarithmic scale. -/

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

theorem bill [Fintype A] {z : A → U u} (l : Tendsto V u atTop)
    (s : ∀ i,z i∈small (rate_top l)) (n : ∀ i,z i≠0) :
    ∃ C : ℝ,∀ᶠ i in u,(∑ j,SigmaUltralog.cost ((z j).rep i))≤ C*rate V i := by
  choose C w using fun j => mem_bddHeight.mp (s j)
  refine ⟨∑ j,2*(C j:ℝ),?_⟩
  filter_upwards [eventually_all.mpr w,eventually_all.mpr (fun j => away (n j))] with i p q
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  have h := cost_pow (q j) 1
  rw [pow_one] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (p j) (by norm_num))

lemma named (e : Samples u v V (single a) T t) (l : Tendsto V u atTop)
    (w : T.Finite) (p : ∀ x∈T,x∈small (rate_top l)) :
    ∃ (A : Type) (_ : Fintype A) (s : ℕ → A → ℕ),
      AlgebraicIndependent ℚ (Z v s) ∧ (∀ j,Z v s j∈small (rate_top (e.top l))) ∧
        ∀ f : Choice t,∀ x∈T,pull (e.projects f) x∈Hull (Z v s) := by
  have h : ∀ x∈pull e.head '' T,x∈small (rate_top (e.top l)) := by
    rintro _ ⟨x,m,rfl⟩
    exact SigmaDouble.along_map (l:=l) e.head (p _ m)
  obtain ⟨A,a,s,m,b,_,k⟩ := SigmaDouble.parameters (l:=e.top l) (w.image _) h
  refine ⟨A,a,s,m,b,fun f x i => ?_⟩
  rw [e.same f i]
  exact k _ ⟨x,i,rfl⟩

#print axioms bill
#print axioms named
end
end SigmaGale
