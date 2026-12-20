import SigmaShiftCompare

/-! A label nearly maximizing an exponent on the logarithmic scale. -/

namespace SigmaShift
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}

def Close (p : ℕ) (u : Ultrafilter ℕ) (N j k : ℕ → ℕ) (d : ℕ) :=
  ∀ᶠ i in u,(p^(j i-k i))^d ≤ N i

omit [Fact p.Prime] in
theorem near (l : Tendsto N u atTop) (S : (ℕ → ℕ) → Prop) (a : S 0)
    (h : ∀ j,S j → ∀ᶠ i in u,p^(j i) ≤ N i^d) (m : ℕ) :
    ∃ b,S b ∧ ∀ j,S j → Close p u N j b m := by
  by_contra! t
  have g (n : ℕ) : ∃ j,S j ∧ ∀ᶠ i in u,(N i)^n ≤ (p^j i)^m := by
    induction n with
    | zero =>
      exact ⟨0,a,by simp⟩
    | succ n ih =>
      obtain ⟨k,w,y⟩ := ih
      obtain ⟨r,x,z⟩ := t k w
      refine ⟨r,x,?_⟩
      filter_upwards [y,Ultrafilter.eventually_not.mpr z,l.eventually (eventually_ge_atTop 1)]
        with i b e s
      have m₁ : N i < (p^(r i-k i))^m := lt_of_not_ge e
      have v : k i ≤ r i := by
        by_contra! c
        rw [Nat.sub_eq_zero_of_le c.le,pow_zero,one_pow] at m₁
        omega
      rw [pow_succ]
      apply (Nat.mul_le_mul b m₁.le).trans
      rw [←mul_pow,←pow_add,Nat.add_sub_of_le v]
  obtain ⟨j,w,q⟩ := g (d*m+1)
  obtain ⟨i,r,t,h'⟩ := ((h _ w).and (q.and (l.eventually (eventually_ge_atTop 2)))).exists
  have x := t.trans (Nat.pow_le_pow_left r m)
  rw [←pow_mul] at x
  exact (Nat.pow_lt_pow_right h' (Nat.lt_succ_self _)).not_ge x

#print axioms near
end
end SigmaShift
