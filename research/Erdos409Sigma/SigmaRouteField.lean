import SigmaRouteScale

/-! The table field and every relative algebraic closure are invariant under positive powers. -/

namespace SigmaRoute
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constants plain)
open SigmaLookup (Small rate rate_top)
open SigmaRange (Dash)
open SigmaQuint (Offset origin here pick next node zero)
open SigmaGenericPair (variableAt)
open SigmaTri (field val source)
open SigmaPackBox (width)
variable {d k m n : ℕ} {u : Ultrafilter ℕ} {N V L J : ℕ → ℕ} {l : Tendsto N u atTop}
variable {A Q : ℕ → ℕ → ℕ} {T : Set (U u)} {x : U u}
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

lemma height (l : Tendsto N u atTop) (v : Tendsto V u atTop)
    (r : ∀ᶠ i in u,N i ≤ V i^k) (h : x∈small (rate_top l)) :
    x∈small (rate_top v) := by
  obtain ⟨C,b⟩ := mem_bddHeight.mp h
  apply mem_bddHeight.mpr
  refine ⟨max C 0 * k,?_⟩
  filter_upwards [b,l.eventually (eventually_ge_atTop 1),r] with i a g e
  have p : 0 ≤ rate N i := Real.log_nonneg (by exact_mod_cast g)
  have w : rate N i ≤ k*rate V i := by
    have q := SigmaUltralog.log_le_nat (show 0< N i from g) e
    rw [Nat.cast_pow,Real.log_pow] at q
    exact q
  apply a.trans
  rw [mul_assoc]
  exact mul_le_mul (le_max_left _ _) w p (le_max_right _ _)

lemma constants_power (p : 0< d) (l : Tendsto N u atTop) :
    constants (top p l) = constants l := by
  ext y
  rw [SigmaTables.mem_constants,SigmaTables.mem_constants,SigmaLookup.mem_lookup,
    SigmaLookup.mem_lookup,lists p]
  exact and_congr_left' ⟨height (k:=d) (top p l) l (.of_forall fun _ => le_rfl),
    height (k:=1) l (top p l) (.of_forall fun _ => by rw [pow_one];exact Nat.le_self_pow p.ne' _)⟩

lemma field_power (p : 0< d) (l : Tendsto N u atTop) :
    x∈field (top p l) T ↔ x∈field l T := by
  let C (F : Subfield (U u)) : Set (U u) := (IntermediateField.adjoin F T).acl
  change x∈C (constants (top p l)) ↔ x∈C (constants l)
  rw [constants_power p l]

#print axioms height
#print axioms constants_power
#print axioms field_power
end
end SigmaRoute
