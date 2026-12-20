import SigmaGaleProfitable

/-! Two consecutive moduli leave enough room for arbitrarily many distinct inputs. -/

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

def root (k n : ℕ) := Nat.nthRoot (k+1) (n^k)
def modAt (k b n : ℕ) := root k n+b+1

lemma lower (k b n : ℕ) : n^k≤ modAt k b n^(k+1) :=
  (Nat.lt_pow_nthRoot_add_one (Nat.succ_ne_zero k) (n^k)).le.trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right (root k n) b) 1) _)

lemma positive (k b n : ℕ) : 0< modAt k b n := Nat.succ_pos _

lemma cheap (k b : ℕ) : Cheap (modAt k b) := by
  intro d
  refine ⟨2*k+1,?_⟩
  filter_upwards [eventually_ge_atTop ((d*(b+3))^(2*(k+1))),eventually_ge_atTop 1] with n e p
  have t : 1≤ root k n := (Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mpr
    (by rw [one_pow];exact Nat.one_le_pow _ _ p)
  have h : d*(modAt k b n+1)≤ d*(b+3)*root k n := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    unfold modAt
    nlinarith
  have u : root k n^(k+1)≤ n^k := (Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mp le_rfl
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [mul_pow,show 2*k+1+1=2*(k+1) by omega,pow_succ' n]
  apply Nat.mul_le_mul e
  rw [mul_comm 2 (k+1),pow_mul,mul_comm 2 k,pow_mul]
  exact Nat.pow_le_pow_left u 2

#print axioms root
#print axioms modAt
#print axioms lower
#print axioms positive
#print axioms cheap
end
end SigmaGale
