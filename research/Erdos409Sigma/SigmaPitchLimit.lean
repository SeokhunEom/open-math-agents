import SigmaPitchTrace

/-! The number of profitable extensions is still at most the initial height exponent. -/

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
open Finset IntermediateField
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}

open SigmaCargo (Scale Mark root Paid seed past tack past_prev past_last prev last count seed_tack read)

theorem Trace.excess {f : Fin (n+1) → Mark} (g : Trace w l L r f (w+1))
    (h : Scale w u V L r) (len : w≤ n) : False := by
  have lim : ∀ᶠ j in u,∀ i,items r (read f Mark.x) j i≤ V j^n := by
    filter_upwards [h.high,h.cap,eventually_all.mpr (fun i => (g.good i).cap),
      l.eventually (eventually_gt_atTop 0)] with j a b c d
    intro i
    refine le_trans ?_ (Nat.pow_le_pow_right d len)
    refine le_trans ?_ (Nat.pow_le_pow_left a w)
    cases i with
    | none => exact b
    | some i => exact c i
  choose modes row m c using fun i => (g.good i).witness
  have pat : Pattern w u V L r (read f Mark.x) (read f Mark.a) (read f Mark.d)
      (read f Mark.y) (read f Mark.b) modes :=
    ⟨h.low,h.high,h.pos,h.cap,eventually_all.mpr row,g.gain,lim⟩
  refine limit_independence l pat h.many ?_ ?_ ?_
  · exact fun i => mem_acl.mp (m i)
  · exact fun i => mem_acl.mp (c i)
  exact SigmaTall.ordered (SigmaTri.initial l h.many) (fun i => (g.good i).fresh)

def Extension (w : ℕ) (l : Tendsto V u atTop) (L : ℕ → ℕ) (T : Set (U u)) :=
  (∃ p,Ready w l L T p ∧ Paid u V L p) ∨
  (∃ p q,Ready w l L T p ∧ Ready w l L (insert (root u p) T) q ∧ Paid u V L q)

lemma iterate (h : ∀ T : Set (U u),T.Finite → N u r∈T → T.ncard≤2*w+1 → Extension w l L T)
    (t : k≤ w+1) : ∃ n,k≤ n ∧ n≤2*k ∧ ∃ f : Fin n → Mark,Trace w l L r f k := by
  induction k with
  | zero => exact ⟨0,le_rfl,le_rfl,_,Trace.init ..⟩
  | succ k ih =>
    obtain ⟨n,a,b,f,g⟩ := ih (by omega)
    have le : (seed (root u) (N u r) f).ncard≤2*w+1 :=
      (count ..).trans (by omega)
    rcases h (seed (root u) (N u r) f) ((Set.finite_range _).insert _) (.inl rfl) le with ⟨p,u₁,v⟩|⟨p,q,u₁,u₂,v⟩
    · exact ⟨n+1,by omega,by omega,_,g.earn u₁ v⟩
    have z := g.free u₁
    rw [←seed_tack] at u₂
    exact ⟨n+2,by omega,by omega,_,z.earn u₂ v⟩

theorem saturate (l : Tendsto V u atTop) (h : Scale w u V L r) :
    ∃ T : Set (U u),T.Finite ∧ N u r∈T ∧ T.ncard≤2*w+1 ∧ ¬Extension w l L T := by
  by_contra fail
  push Not at fail
  obtain ⟨n,a,_,f,g⟩ := iterate fail (k:=w+1) le_rfl
  cases n with
  | zero => omega
  | succ n => exact g.excess h (by omega)

#print axioms Trace.excess
#print axioms iterate
#print axioms saturate
end
end SigmaPitch
