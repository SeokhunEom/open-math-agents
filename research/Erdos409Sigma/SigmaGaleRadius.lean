import SigmaGaleModuli

/-! The moduli save a prescribed fraction of the full logarithmic scale. -/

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

lemma Cheap.size (h : Cheap m) : ∀ᶠ n in atTop,m n≤ n^6 := by
  obtain ⟨k,t⟩ := h 1
  filter_upwards [t,eventually_ge_atTop 1] with n e p
  rw [one_mul] at e
  have w := (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero k)).mp
    (e.trans (Nat.pow_le_pow_right p (Nat.le_succ k)))
  exact (Nat.le_of_succ_le w).trans (Nat.le_self_pow (by decide) _)

lemma close (b : ℕ) (e : 1≤((k:ℝ)+1)*ε) {n : ℕ} (p : 0< n) :
    log n≤ log (modAt k b n)+ε*log n := by
  have h := log_le_nat (pow_pos p k) (lower k b n)
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at h
  push_cast at h
  have t := Real.log_natCast_nonneg n
  apply le_of_mul_le_mul_left _ (show 0<(k:ℝ)+1 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right e t]

def gap (m a : ℕ) := m-a%m
def next (m a : ℕ) := a/m+1

lemma shifted (m a : ℕ) (h : 0< m) : m*next m a=a+gap m a := by
  have z := Nat.mod_add_div a m
  have r := Nat.mod_lt a h
  rw [next,mul_add,mul_one,gap]
  omega

#print axioms Cheap.size
#print axioms close
#print axioms shifted
end
end SigmaGale
