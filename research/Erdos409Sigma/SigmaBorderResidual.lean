import SigmaBorderSizes

/-! A denominator of size N to exponent one is at worst a simple pole at primes larger than N. -/

namespace SigmaBorder
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}
open SigmaSharp (factor area derivatives output components cancel divide_num)
open SigmaThreeMin (Step)
variable {M T : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}
open SigmaBand (margin)
variable {X Y D H : U u}
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}
open SigmaCombine (triple ok)
open SigmaOrbit (boundedHeight)
variable {α β γ : ℝ} {f g h : U u}

lemma full_of_pole (l : Tendsto N u atTop)
    (p : ∀ᶠ i in u,(r i).Prime) (h : ∀ᶠ i in u,N i≤r i) (v : x∉place u r) :
    Full u N x := by
  intro b e k
  obtain ⟨d,g,w⟩ := exists_between e
  obtain ⟨i,a,c,ns,m,n⟩ := (p.and (h.and ((Ultrafilter.eventually_not.mpr (mem_place.not.mp v)).and
    ((k d g).and ((rate_top l).eventually (eventually_gt_atTop 0)))))).exists
  rw [a.coprime_iff_not_dvd,not_not] at ns
  have t : 0<N i := Nat.pos_of_ne_zero (by intro z; simp [rate,z] at n)
  have s := log_le_nat t (c.trans (Nat.le_of_dvd (x.rep i).den_pos ns))
  exact (mul_lt_of_lt_one_left n w).not_ge (s.trans m)

lemma enter (l : Tendsto N u atTop) (p : ∀ᶠ i in u,(r i).Prime) (h : ∀ᶠ i in u,N i≤r i)
    (v : x∈regular l) : x∈place u r := by
  by_contra w
  apply full_of_pole l p h w 0 zero_lt_one
  exact fun _ k => (mem_regular.mp v) _ k

lemma fall_reg (p : ∀ᶠ i in u,(r i).Prime) (v : x⁻¹∉place u r) (h : x∈regular l) :
    x/variableAt u r∈regular l := by
  apply mem_regular.mpr
  refine Tiny.mono (mem_regular.mp h) ?_
  filter_upwards [SigmaPlace.fall p v] with i b
  exact log_le_nat (Rat.den_pos _) (Nat.le_of_dvd (Rat.den_pos _) b)

#print axioms full_of_pole
#print axioms enter
#print axioms fall_reg
end
end SigmaBorder
