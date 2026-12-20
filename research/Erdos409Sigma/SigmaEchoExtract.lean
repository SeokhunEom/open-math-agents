import SigmaEchoEquation

/-! A single combined coefficient descends to coefficients with one uniform height multiplier. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (Flow ShortOrder box powers source output Resonance)
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}

def Response (M : ℕ → ℕ) (C ε : ℝ) (H : Subfield (U u)) (D : U u → U u) (s : U u) :=
  ∃ m n : ℤ,m.natAbs≤216 ∧ n.natAbs≤216 ∧ (m≠0 ∨ n≠0) ∧
    ∃ c∈H,c≠0 ∧ D c=((m:U u)+n*s)*c ∧
      ∀ᶠ i in u,height (c.rep i)≤ C*(ε*rate M i)

lemma extract (t : Tendsto (scale M ε) (together v u) atTop)
    (h : Signal (family v H ⊓ small t) (action v D) (combine v u s)) :
    ∃ C : ℝ,∀ᶠ i in v,Response M C (ε i) (H i) (D i) (s i) := by
  obtain ⟨m,n,p,q,r,c,⟨g,b⟩,z,e⟩ := h
  change c∈small t at b
  rw [←all c,within t] at b
  obtain ⟨C,hC⟩ := b
  rw [←all c,neq] at z
  rw [←all c,action_at,←log_rate,compare] at e
  refine ⟨C,?_⟩
  filter_upwards [show ∀ᶠ i in v,split c i∈H i from g,hC,z,e] with i j a w k
  exact ⟨m,n,p,q,r,split c i,j,w,k,a⟩

#print axioms Response
#print axioms extract
end
end SigmaEcho
