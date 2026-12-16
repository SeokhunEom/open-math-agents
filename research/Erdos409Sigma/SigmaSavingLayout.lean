import SigmaSavingCell

/-! Assemble the shared parameters, initial states and transition coordinates into two types of charts. -/

namespace SigmaSaving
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
open SigmaRank (Cell Chart)
variable {A I J K : Type} [Field K]
variable {N Q : ℕ} {s : A → ℕ} {X r z : I → ℕ} {q a y b : J → ℕ}

abbrev Axis (A I J : Type) := A ⊕ I ⊕ J
abbrev Menu (J : Type) := Option (J → Chart)
abbrev join {R : Type} (s : A → R) (X : I → R) (q : J → R) : Axis A I J → R :=
  Sum.elim s (Sum.elim X q)

def charts (s : A → K) (X z : I → K) (q a : J → K) : Menu J → Axis A I J → K
  | none => join s z q
  | some c => join s X (fun j => SigmaRank.point (q j) (a j) (c j))

def jac (Q : K) (s : A → K) (X z : I → K) (q a : J → K) : Menu J → Axis A I J → K
  | none => join (fun i => 1/s i) (fun i => 1/(Q*z i)) (fun j => 1/q j)
  | some c => join (fun i => 1/s i) (fun i => 1/X i)
    (fun j => SigmaRank.factor (q j) (a j) (c j)/q j)

def multipliers (A : Type) (Q : ℕ) (r : I → ℕ) (q y : J → ℕ) : Axis A I J → ℚ :=
  join (fun _ => 1) (fun i => (r i:ℚ)*Q) (fun j => (q j:ℚ)*y j)

abbrev rat {R : Type} (s : R → ℕ) : R → ℚ := fun i => s i

structure Box (N Q : ℕ) (s : A → ℕ) (X r z : I → ℕ) (q a y b : J → ℕ) : Prop where
  pos : 0 < Q
  hi : Q ≤ N
  par : ∀ i,0 < s i
  prime : ∀ i, (r i).Prime
  above : ∀ i, N < r i
  root : ∀ i, ∃ d : ℕ,0 < d ∧ X i = d*(r i)^2
  integral : ∀ i,0 < z i
  step : ∀ j, Cell N (q j) (a j) (y j) (b j)

lemma Box.pick (e : Box N Q s X r z q a y b) (v : FinPlace ℚ) :
    ∃ t, ∀ i,fee (charts (rat s) (rat X) (rat z) (rat q) (rat a) t i) v.place ≤
      log (v.abv (multipliers A Q r q y i *
        jac (Q:ℚ) (rat s) (rat X) (rat z) (rat q) (rat a) t i)) := by
  by_cases h : v.abv (Q:ℚ) = 1
  · choose c w using fun j => keep_cell (e.step j) v
    refine ⟨some c,?_⟩
    rintro (i|i|j)
    · exact shared v (e.par i)
    · obtain ⟨d,p,g⟩ := e.root i
      simpa only [charts,join,Sum.elim_inr,Sum.elim_inl,multipliers,jac,rat,g,
        Nat.cast_mul,Nat.cast_pow] using keep_root h (e.prime i).pos p
    exact w j
  have g := SigmaRank.ord_strict (P := v)
    (show (Q:ℤ) ≠ 0 by exact_mod_cast e.pos.ne') (by rw [Int.cast_natCast];exact h)
  refine ⟨none,?_⟩
  rintro (i|i|j)
  · exact shared v (e.par i)
  · exact swap_root e.pos g (e.prime i) (e.hi.trans_lt (e.above i)) (e.integral i)
  exact swap_cell e.pos e.hi g (e.step j)

#print axioms Box.pick
end
end SigmaSaving
