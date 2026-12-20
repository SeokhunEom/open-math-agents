import SigmaInclinePlaces

/-! The three prime charts recover the full logarithmic height of a relative slope. -/

namespace SigmaIncline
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
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}

def Bid (s : ℚ) (v : Place ℚ) (p d : ℚ) :=
  p≠0 ∧ d≠0 ∧ earn s v+fee p v≤ log (v.abv d)

lemma bid {v : Place ℚ} {p d : ℚ} (hp : p≠0) (f : fee p v=0)
    (t : v.abv d=max 1 (v.abv s)) : Bid s v p d := by
  have u : 0< v.abv d := by rw [t];exact lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨hp,(v.abv.pos_iff.mp u),?_⟩
  rw [earn_log,f,add_zero,t]

def Offers (q r a : ℕ) (s : ℚ) (v : Place ℚ) :=
  Bid s v q 1 ∨ Bid s v r s ∨ Bid s v a (-2*(1+s))

lemma cover (g : Split q r a) (s : ℚ) (v : Place ℚ) : Offers q r a s v := by
  have qn : (q:ℚ)≠0 := by exact_mod_cast g.pq.pos.ne'
  have rn : (r:ℚ)≠0 := by exact_mod_cast g.pr.pos.ne'
  have an : (a:ℚ)≠0 := by exact_mod_cast g.pos.ne'
  cases v with
  | inf v =>
    have z (x : ℚ) : fee x (.inf v)=0 := le_antisymm (penalty_le ..) (penalty_nonneg ..)
    rcases le_total ((Place.inf v).abv s) 1 with t|t
    · exact .inl (bid qn (z _) (by rw [map_one,max_eq_left t]))
    exact .inr (.inl (bid rn (z _) (max_eq_right t).symm))
  | fin v =>
    by_cases h : v.abv (q:ℚ) = 1
    · rcases le_or_gt (v.abv s) 1 with t|t
      · exact .inl (bid qn (fee_zero h) (by rw [map_one];exact (max_eq_left t).symm))
      by_cases e : v.abv (r:ℚ) = 1
      · exact .inr (.inl (bid rn (fee_zero e) (max_eq_right t.le).symm))
      obtain ⟨f,l⟩ := units g.pr g.oddr e g.pos g.ra
      exact .inr (.inr (bid an (fee_zero f) (extra v l t.ne')))
    obtain ⟨j,_⟩ := units g.pq g.oddq h g.pr.pos ((Nat.coprime_primes g.pq g.pr).mpr g.qr)
    rcases lt_or_ge (v.abv s) 1 with t|t
    · obtain ⟨f,l⟩ := units g.pq g.oddq h g.pos g.qa
      exact .inr (.inr (bid an (fee_zero f) (extra v l t.ne)))
    exact .inr (.inl (bid rn (fee_zero j) (max_eq_right t).symm))

#print axioms bid
#print axioms cover
end
end SigmaIncline
