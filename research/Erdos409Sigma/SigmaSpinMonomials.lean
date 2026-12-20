import SigmaSpinKernel

/-! At least one squared prime survives, and so does its extremal monomial. -/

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

lemma power_test (p : ∀ᶠ i in u,(y i).Prime) (l : Tendsto y u atTop)
    (a q r : ℕ → ℕ) (i : Cube 2) :
    (kernel u y p l (room u a q r)).mkQ (powers (N u a) (N u q) (N u r) 2 i)≠0 ↔
    survives (¬Vanishes u y (N u a)) (¬Vanishes u y (N u q)) (¬Vanishes u y (N u r)) i := by
  rw [Ne,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  change ¬(_∈room u a q r ∧ Vanishes u y _) ↔ _
  rw [and_iff_right (has _ _ _ _)]
  have h (x : ℕ → ℕ) : N u x∈place u y := nat_place u y x
  unfold powers survives
  rw [product p (mul_mem (pow_mem (h a) _) (pow_mem (h q) _)) (pow_mem (h r) _),
    product p (pow_mem (h a) _) (pow_mem (h q) _),powering p (h a),
    powering p (h q),powering p (h r),and_assoc]

lemma one_alive (p : ∀ᶠ i in u,(y i).Prime) (m : ∀ᶠ i in u,(q i).Prime)
    (k : ∀ᶠ i in u,q i≠y i) : ¬Vanishes u y (N u q) := by
  have c : ∀ᶠ i in u,(y i).Coprime (q i) := by
    filter_upwards [p,m,k] with i t g v
    exact (Nat.coprime_primes t g).mpr v.symm
  exact (local_unit p (nat_place u y q)).mpr
    ⟨prime_nz m,nat_place ..,nat_inverse c (m.mono fun _ a => a.pos)⟩

include h in
lemma Sample.alive : ¬Vanishes u y (N u q) ∨ ¬Vanishes u y (N u r) := by
  by_cases t : ∀ᶠ i in u, q i≠y i
  · exact .inl (one_alive h.py h.pq t)
  right
  apply one_alive h.py h.pr
  filter_upwards [h.live,Ultrafilter.eventually_not.mpr t] with i g m
  obtain ⟨_,_,_,_,_,_,_,_,n⟩ := g
  exact (not_not.mp m) ▸ n.symm

#print axioms power_test
#print axioms one_alive
#print axioms Sample.alive
end
end SigmaSpin
