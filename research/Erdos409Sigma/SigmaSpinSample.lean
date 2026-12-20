import SigmaSpinConstant

/-! Work with the three prime observations over their differential constants. -/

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

structure Sample (u : Ultrafilter ℕ) (D : Derivation ℚ (U u) (U u)) (s : ℚ)
    (a q r y : ℕ → ℕ) : Prop where
  live : ∀ᶠ i in u, Room s (a i) (q i) (r i)
  aq : ∀ᶠ i in u,(a i).Prime
  pq : ∀ᶠ i in u,(q i).Prime
  pr : ∀ᶠ i in u,(r i).Prime
  py : ∀ᶠ i in u,(y i).Prime
  nonzero : s≠0
  valid : 1+s≠0
  ca : D (N u a)=(-2*(1+s)) • N u a
  cq : D (N u q)=N u q
  cr : D (N u r)=s • N u r

def input (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) : Set (U u) := {N u a, N u q, N u r}

variable (h : Sample u D s a q r y)

lemma inside (u : Ultrafilter ℕ) (a q r y : ℕ → ℕ) :
    input u a q r⊆place u y := by
  rintro x (rfl|rfl|rfl) <;> exact nat_place ..

lemma counts (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) :
    (input u a q r).Finite := by unfold input; simp

lemma test_integral (f : ∀ w∈P, w∈place u y) (t : x∈Algebra.adjoin P (input u a q r)) :
    x∈place u y := by
  induction t using Algebra.adjoin_induction with
  | mem _ e => exact inside _ _ _ _ _ e
  | algebraMap v => exact f _ v.property
  | add _ _ _ _ p q => exact add_mem p q
  | mul _ _ _ _ p q => exact mul_mem p q

include h in
lemma Sample.nz : source (N u a) (N u q) (N u r)≠0 :=
  mul_ne_zero (prime_nz h.aq) (pow_ne_zero _ (mul_ne_zero (prime_nz h.pq) (prime_nz h.pr)))

#print axioms inside
#print axioms counts
#print axioms test_integral
#print axioms Sample.nz
end
end SigmaSpin
