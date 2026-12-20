import SigmaPitchSquare

/-! One extra rational function of the three primes suffices at every place over the target. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
open SigmaSpin (input fixedPart)
open SigmaContact (output G)

def primeField (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) := Subfield.closure (input u a q r)

lemma core (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) :
    input u a q r ⊆ primeField u a q r := Subfield.subset_closure

lemma least (e : N u a∈P) (i : N u q∈P) (j : N u r∈P) :
    primeField u a q r ≤ P := by
  apply Subfield.closure_le.mpr
  rintro x (rfl|rfl|rfl) <;> assumption

lemma included (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) :
    output (N u a) (N u q) (N u r)∈ primeField u a q r := by
  have ha := core u a q r (show N u a∈input u a q r by simp [input])
  have hq := core u a q r (show N u q∈input u a q r by simp [input])
  have hr := core u a q r (show N u r∈input u a q r by simp [input])
  unfold output G
  repeat' first | assumption | apply sub_mem | apply add_mem | apply mul_mem | apply pow_mem | apply one_mem

theorem choice (h : SigmaSpin.Sample u D s a q r y) (l : Tendsto y u atTop)
    (t : ∀ᶠ i in u,0< b i) (bound : primeField u a q r ≤ small (rate_top l))
    (m : output (N u a) (N u q) (N u r)=N u b*N u y^2) :
    ∃ x∈primeField u a q r,x≠0 ∧ ld D x≠0 ∧ Pays u y x (ld D x) := by
  rcases h.ticket l (core u a q r) bound m with ⟨p,v⟩|⟨x,d,j,k⟩
  · refine ⟨_,m ▸ included u a q r,?_,nonzero p,regular_price h.py t v p⟩
    exact mul_ne_zero (mk_ne_zero.mpr (t.mono fun _ e => Nat.cast_ne_zero.mpr e.ne'))
      (pow_ne_zero 2 (prime_nz h.py))
  exact ⟨x,d,j.1,nonzero k,unit_price h.py j k⟩

lemma vanishing {δ : Derivation ℚ (U u) (U u)}
    (ha : δ (N u a)=0) (hq : δ (N u q)=0) (hr : δ (N u r)=0)
    (m : x∈ primeField u a q r) : δ x=0 := by
  have h : primeField u a q r ≤ fixedPart δ ⊤ :=
    least ⟨Subfield.mem_top _,ha⟩ ⟨Subfield.mem_top _,hq⟩ ⟨Subfield.mem_top _,hr⟩
  exact (h m).2

#print axioms least
#print axioms included
#print axioms choice
#print axioms vanishing
end
end SigmaPitch
