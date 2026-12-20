import SigmaBridgeNext

/-! At modulus primes use the affine shift. Elsewhere choose both charts independently. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
variable {A I K : Type} [Field K]
variable {M Q : ℕ} {s : A → ℕ} {X g z q a y b : I → ℕ}

abbrev Menu (I : Type) := Option ((I → Bool) × (I → Chart width))

def charts (s : A → K) (X z q a : I → K) : Menu I → Axis A I I → K
  | none => join s z q
  | some c => join s (fun i => pick (X i) (a i) (q i) (c.1 i))
      (fun i => point (q i) (a i) (c.2 i))

def jac (Q : K) (s : A → K) (X g z q a : I → K) : Menu I → Axis A I I → K
  | none => join (fun j => 1/s j) (fun i => 1/(Q*z i)) (fun i => 1/q i)
  | some c => join (fun j => 1/s j) (fun i => cost (X i) (g i) (a i) (q i) (c.1 i))
      (fun i => factor (q i) (a i) (c.2 i)/q i)

structure Box (M Q : ℕ) (s : A → ℕ) (X g z q a y b : I → ℕ) : Prop where
  pos : 0< Q
  hi : Q≤ M
  par : ∀ j,0< s j
  start : ∀ i,0< X i
  slope : ∀ i,0< g i
  cop : ∀ i,(q i).Coprime (g i)
  integral : ∀ i,0< z i
  step : ∀ i,Cell width M (q i) (a i) (y i) (b i)

variable (e : Box M Q s X g z q a y b)
include e

lemma Box.local_choice (v : FinPlace ℚ) :
    ∃ t,∀ i,fee (charts (rat s) (rat X) (rat z) (rat q) (rat a) t i) v.place ≤
      log (v.abv (multipliers A Q q q y i *
        jac (Q:ℚ) (rat s) (rat X) (rat g) (rat z) (rat q) (rat a) t i)) := by
  by_cases h : v.abv (Q:ℚ)=1
  · have j (i) : (q i).Coprime Q := (e.step i).px.coprime_iff_not_dvd.mpr
      (fun d => (e.hi.trans_lt (e.step i).low).not_ge (Nat.le_of_dvd e.pos d))
    choose c w using fun i => select (e.start i) (e.slope i) (e.cop i)
      (e.step i).ap (e.step i).xp (j i) h
    choose d u using fun i => keep_cell (e.step i) v
    refine ⟨some (c,d),?_⟩
    rintro (i|i|i)
    · exact shared v (e.par i)
    · exact w i
    exact u i
  have t := SigmaRank.ord_strict (P:=v)
    (show (Q:ℤ)≠0 by exact_mod_cast e.pos.ne') (by rw [Int.cast_natCast];exact h)
  refine ⟨none,?_⟩
  rintro (i|i|i)
  · exact shared v (e.par i)
  · exact swap_root e.pos t (e.step i).px (e.hi.trans_lt (e.step i).low) (e.integral i)
  exact swap_cell e.pos e.hi t (e.step i)

#print axioms Box.local_choice
end
end SigmaBridge
