import SigmaSailShapes

/-! Transfer the fourth-power case to the general polynomial criterion. -/

namespace SigmaSail
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog
open SigmaLookup (rate rate_top Base Short lookup)
open SigmaWake (Transition quartic Strong)
open SigmaHarbor (Restorable)
open SigmaTri (cl)
open IntermediateField
variable {u : Ultrafilter ℕ} {M a q r x y b t p : ℕ → ℕ}
variable {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {X : ℕ → ℕ → ℕ} {n : ℕ}

lemma power (g : ∀ᶠ i in u,Power (M i) (x i) (a i) (q i) (r i) (y i) (b i)) :
    Transition u M 8 4 quartic q a y b := by
  refine ⟨by decide,SigmaWake.four,g.mono fun _ h => ⟨h.pq.pos,h.pa.pos,h.cp⟩,
    g.mono fun _ h => h.unit,?_,g.mono fun _ h => h.py,g.mono fun _ h => h.high.le,
    g.mono fun _ h => h.pos,SigmaWake.lift_four (g.mono fun _ h => h.step)⟩
  filter_upwards [g] with i h
  exact ⟨h.large.le.trans ((Nat.le_self_pow (by decide : 4≠0) _).trans
    (Nat.le_mul_of_pos_left _ h.pa.pos)),h.cap⟩

lemma process (h : Strong l E)
    (g : ∀ᶠ i in u,Row (M i) (x i) (t i) (a i) (q i) (r i) (y i) (b i))
    (s : N u x∈E) :
    N u a∈E ∧ N u q∈E ∧ N u r∈E ∧ N u t∈E := by
  rw [N_eq (g.mono fun _ e => e.output),SigmaRank.eval_state]
  by_cases v : ∀ᶠ i in u,Power (M i) (x i) (a i) (q i) (r i) (y i) (b i)
  · rw [N_eq (v.mono fun _ e => e.eq),N_mul,SigmaWake.N_pow] at s
    obtain ⟨a₀,q₀,w⟩ := h.powers (power v) s
    exact ⟨a₀,q₀,by rw [N_eq (v.mono fun _ e => e.double)];exact q₀,w⟩
  exact h.toClosed.mixed ((g.and (Ultrafilter.eventually_not.mpr v)).mono
    fun _ e => e.1.path.resolve_right e.2) s

#print axioms power
#print axioms process
end
end SigmaSail
