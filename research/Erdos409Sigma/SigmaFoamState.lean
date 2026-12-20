import SigmaFoamLink

/-! A valid polynomial state with a root-free disk propagates one step with the same degree bound. -/

namespace SigmaFoam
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
open SigmaGale (Axis AtMost evaluates)
open SigmaDenominators (regular mem_regular nat_mem)
open SigmaHeavy (Rough)
open SigmaIntegralPaths (Whole Models)
open Polynomial
variable {u : Ultrafilter ℕ} {V a q r x b m y z : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)}
variable {f : Polynomial (constantField l)} {W : U u} {k n d : ℕ}
variable {F G H : ℕ → ℚ[X]} {J : ℕ → ℤ[X]}
open SigmaSail (Row Possible)
open SigmaTide (input output part geom Safe Actual step)
variable {A B D : ℕ → ℤ[X]} {c : ℕ → ℕ}
variable {I J₀ U₀ Q R : ℤ[X]} {L t n₀ c₀ b₀ q₀ r₀ y₀ z₀ : ℕ}
variable {w : ℤ} {ρ : ℝ}

structure Ready (I : ℤ[X]) (t n k : ℕ) (ρ : ℝ) : Prop where
  value : eval (t:ℤ) I=(n:ℤ)
  small : I.natDegree≤ k
  safe : Safe I t ρ

lemma Link.next (e : Link I t n₀ c₀) (h : Ready I t n₀ k ρ)
    (p : 2≤ρ) (j : |(t:ℝ)-w|≤ρ) :
    Ready (step w I) t c₀ k (ρ-3) := by
  have y := e.ne
  obtain ⟨_,A,Q,R,b,rfl,f⟩ := e
  have z : Safe (input A Q R) (t:ℤ) ρ := by simpa using h.safe
  have u : |((t:ℤ):ℝ)-w|≤ρ := by simpa using j
  obtain ⟨a,d⟩ := b.read z p u
  rw [a]
  exact ⟨f,(SigmaTide.degree y).trans h.small,by simpa using d⟩

def path (w : ℤ) (I : ℤ[X]) (j : ℕ) := (step w)^[j] I
lemma path_zero : path w I 0=I := rfl
lemma path_succ : path w I (n+1)=step w (path w I n) :=
  Function.iterate_succ_apply' ..

#print axioms Ready
#print axioms Link.next
#print axioms path
#print axioms path_zero
#print axioms path_succ
end
end SigmaFoam
