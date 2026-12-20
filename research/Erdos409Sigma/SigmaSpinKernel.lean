import SigmaSpinSurvivors

/-! Test the derivative on a finite-dimensional subspace of the generated field. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog SigmaVojta
open scoped Classical
open SigmaPlace
open SigmaGenericPair (variableAt)
open SigmaLookup (rate rate_top)
open SigmaLocalization (weight drop weigh valuation)
open Real (log)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {m n : ℕ} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
variable (h : Sample u D s a q r y)

def kernel (u : Ultrafilter ℕ) (y : ℕ → ℕ) (p : ∀ᶠ i in u,(y i).Prime)
    (l : Tendsto y u atTop) (W : Submodule ℚ (U u)) : Submodule ℚ (U u) where
  carrier := {x | x∈W ∧ Vanishes u y x}
  zero_mem' := ⟨W.zero_mem,by unfold Vanishes; rw [zero_div];exact zero_mem _⟩
  add_mem' := fun a b => ⟨W.add_mem a.1 b.1,by
    unfold Vanishes
    rw [add_div]
    exact add_mem a.2 b.2⟩
  smul_mem' := fun c _ a => ⟨W.smul_mem c a.1,by
    rw [Rat.smul_def,mul_comm]
    exact vanish_mul a.2 (mapped_scalar p l _)⟩

def room (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) := box ℚ (N u a) (N u q) (N u r) 2

lemma has (a q r : ℕ → ℕ) (i : Cube 2) :
    powers (N u a) (N u q) (N u r) 2 i∈room u a q r :=
  Submodule.subset_span ⟨i,rfl⟩

lemma starting (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) :
    output (N u a) (N u q) (N u r)∈room u a q r := by
  rw [←expansion]
  exact Submodule.sum_mem _ fun i _ => has _ _ _ _

lemma within (i : input u a q r⊆P) (h : x∈room u a q r) : x∈P := by
  have a₀ : N u a∈P := i (by simp [input])
  have q₀ : N u q∈P := i (by simp [input])
  have r₀ : N u r∈P := i (by simp [input])
  unfold room box at h
  induction h using Submodule.span_induction with
  | mem x k =>
    obtain ⟨j,rfl⟩ := k
    exact P.mul_mem (P.mul_mem (P.pow_mem a₀ _) (P.pow_mem q₀ _)) (P.pow_mem r₀ _)
  | zero => exact P.zero_mem
  | add _ _ _ _ h g => exact P.add_mem h g
  | smul c z _ h =>
    rw [Rat.smul_def]
    exact P.mul_mem (show (c:U u)∈P from
      (show ((c:P).val:U u)=(c:U u) from map_ratCast P.subtype c) ▸ (c:P).property) h

#print axioms kernel
#print axioms has
#print axioms starting
#print axioms within
end
end SigmaSpin
