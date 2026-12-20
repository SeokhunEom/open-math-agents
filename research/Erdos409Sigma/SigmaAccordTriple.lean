import SigmaAccordAdjoin

/-! Each one of the three primes determines both others and the following state algebraically. -/

namespace SigmaAccord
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
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}
variable {T : Set (U u)} {x a c y b q : ℕ → ℕ}
open SigmaCargo (Scale Mark root Paid Pair pairs normal normal_swap one)

def determines (l : Tendsto V u atTop) (T : Set (U u))
    (x a q y b p : ℕ → ℕ) :=
  let E := field l (insert (N u p) T)
  N u x∈E ∧ N u a∈E ∧ N u q∈E ∧ N u b*(N u y)^2∈E

lemma finish {S : Set (U u)} (g : pairs u V L w x a q y b)
    (h : normal u x a q∈field l S) (s : N u x∈field l S) (t : N u q∈field l S) :
    N u a∈field l S ∧ N u b*(N u y)^2∈field l S := by
  have n : N u x≠0 := mk_ne_zero.mpr (g.mono fun _ p => Nat.cast_ne_zero.mpr p.px.ne_zero)
  have v := SigmaCargo.separate g h t
  have k := SigmaCargo.divide n v.1 s
  refine ⟨k,?_⟩
  rw [SigmaCargo.advance (g.mono fun _ e => e.cell),SigmaCargo.out]
  exact sub_mem (mul_mem (mul_mem v.2 (add_mem k (one_mem _)))
    (add_mem (add_mem (pow_mem s _) s) (one_mem _))) (one_mem _)

theorem triple (s : Saturated w l L T) (g : pairs u V L w x a q y b)
    (h : normal u x a q∈field l T) :
    determines l T x a q y b x ∧ determines l T x a q y b a ∧ determines l T x a q y b q ∧
    (N u x∈field l T ↔ N u a∈field l T) ∧ (N u a∈field l T ↔ N u q∈field l T) := by
  have d (p : ℕ → ℕ) (ex : N u x∈field l (insert (N u p) T))
      (eq : N u q∈field l (insert (N u p) T)) : determines l T x a q y b p := by
    have le : field l T ≤ field l (insert (N u p) T) :=
      acl_mono (adjoin.mono _ _ _ (Set.subset_insert _ _))
    obtain ⟨ea,w⟩ := finish g (le h) ex eq
    exact ⟨ex,ea,eq,w⟩
  have i (p : ℕ → ℕ) : N u p∈field l (insert (N u p) T) := le_acl _ (subset_adjoin _ _ (.inl rfl))
  obtain ⟨d₁,d₂,z⟩ := SigmaCargo.pair_bound s.previous g h
  obtain ⟨e₁,e₂⟩ := downstream s g h
  have u₂ : N u a∈field l T ↔ N u q∈field l T :=
    ⟨fun m => (known s g h m).2.1,fun m => (SigmaCargo.finish s.previous g h m).2.1⟩
  exact ⟨d x (i x) d₂,d a e₁ e₂,d q d₁ (i q),z.symm.trans u₂.symm,u₂⟩

#print axioms finish
#print axioms triple
end
end SigmaAccord
