import SigmaFoamSpecialize

/-! An integral model of a permitted arithmetic row satisfies the hypotheses of the deterministic transition. -/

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

lemma prime_eval {t n : ℕ} {P : ℤ[X]} (h : eval (t:ℤ) P=n) (p : n.Prime) :
    Prime (eval (t:ℤ) P) := by rwa [h,Int.prime_iff_natAbs_prime,Int.natAbs_natCast]

lemma Match.actual (h : Match I t b₀ q₀ r₀ U₀ Q R)
    (v : Row L n₀ c₀ b₀ q₀ r₀ y₀ z₀) (g : 2≤ L) : Actual t U₀ Q R := by
  have e : L< q₀ ∧ b₀≠q₀ ∧ b₀≠r₀ ∧ (r₀=1 ∨ L< r₀) := by
    rcases v.path with ⟨_,⟨e,k⟩|⟨_,k⟩⟩|k
    · exact ⟨k.low,k.ne.symm,by rw [e];exact v.pa.ne_one,.inl e⟩
    · exact ⟨k.low,k.xa.symm,k.qa.symm,.inr k.lowq⟩
    have z := (Nat.coprime_primes k.pq k.pa).mp k.cp
    exact ⟨k.large,z.symm,by rw [k.double];exact z.symm,.inr (k.double.symm ▸ k.large)⟩
  refine ⟨prime_eval h.first v.pa,prime_eval h.mid v.pq,?_,?_,?_,?_,?_⟩
  · rw [h.first];exact_mod_cast v.pa.two_le
  · rw [h.mid];omega
  · rcases v.pr with j|j
    · exact .inl (h.one.mpr j)
    exact .inr ⟨prime_eval h.last j,by rw [h.last];have := j.ne_one;omega⟩
  · intro a
    have k := h.first
    rw [a,h.mid] at k
    omega
  intro a
  have k := h.first
  rw [a,h.last] at k
  omega

#print axioms prime_eval
#print axioms Match.actual
end
end SigmaFoam
