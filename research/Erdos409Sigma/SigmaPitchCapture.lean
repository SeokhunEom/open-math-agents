import SigmaPitchLimit

/-! One saturated field includes all triples with a controlled rational power ratio. -/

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


open SigmaCargo (Pair pairs normal)
open SigmaSpin (Room)
variable {T : Set (U u)} {x a q y b : ℕ → ℕ} {s : ℚ}

structure Saturated (w : ℕ) (l : Tendsto V u atTop) (L : ℕ → ℕ) (T : Set (U u)) : Prop where
  stop : ¬Extension w l L T

lemma spaces (l : Tendsto V u atTop) (h : Scale w u V L r) :
    ∃ T : Set (U u),T.Finite ∧ N u r∈field l T ∧ T.ncard≤2*w+1 ∧ Saturated w l L T := by
  obtain ⟨T,t,b,e,j⟩ := saturate l h
  exact ⟨T,t,le_acl _ (subset_adjoin _ _ b),e,⟨j⟩⟩

lemma Saturated.previous (h : Saturated w l L T) : SigmaAccord.Saturated w l L T := by
  constructor
  rintro (⟨p,z,v⟩|⟨p,q,z,g,v⟩)
  · exact h.stop (.inl ⟨p,from_accord z,v⟩)
  exact h.stop (.inr ⟨p,q,from_accord z,from_accord g,v⟩)

theorem capture (h : Saturated w l L T) (g : pairs u V L w x a q y b)
    (m : normal u x a q∈field l T) (room : ∀ᶠ n in u,Room s (a n) (x n) (q n))
    (sn : s≠0) (sv : 1+s≠0) (v : chord s (N u x) (N u q)∈field l T) :
    N u x∈field l T := by
  by_contra z
  let p : Mark := ⟨x,q,a,y,b⟩
  have ok : Ready w l L T p := by
    refine ⟨g.mono fun _ e => e.swap.aux.2,z,some s,?_,m,v⟩
    exact (g.and room).mono fun _ e => ⟨e.1,e.2,sn,sv⟩
  exact h.stop (.inl ⟨p,ok,g.mono fun _ e => e.high.le⟩)

#print axioms spaces
#print axioms Saturated.previous
#print axioms capture
end
end SigmaPitch
