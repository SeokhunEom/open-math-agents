import SigmaPitchBase

/-! Any remaining balanced triple has genuinely varying slope outside the whole saturated field. -/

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
open SigmaTables (constantField)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaPlace (prime_nz)
variable {z r₀ : U u} {D : Derivation ℚ (U u) (U u)}

def Balanced (u : Ultrafilter ℕ) (a x q : ℕ → ℕ) :=
  ∀ s : ℚ,∀ᶠ i in u,Room s (a i) (x i) (q i)

theorem changing (h : Saturated w l L T) (g : pairs u V L w x a q y b)
    (m : normal u x a q∈field l T) (room : Balanced u a x q)
    (n : N u x∉field l T) (f : ∀ z∈base l T,D z=0) (d : D (N u x)=N u x) :
    D (ld D (N u q))≠0 := by
  obtain ⟨e,_⟩ := SigmaAccord.triple h.previous g m
  have k : N u q∈((base l T).adjoinSet {N u x}).acl := by
    rw [insert_point,bridge]
    exact e.2.2.1
  have nx : N u x≠0 := prime_nz (g.mono fun _ p => p.px)
  have nq : N u q≠0 := prime_nz (g.mono fun _ p => p.pq)
  intro v
  obtain ⟨s,_,c⟩ := stationary f nx nq d k v
  exact n (complete h g m (room s) (bridge.mp c)).1

theorem moving (h : Saturated w l L T) (g : pairs u V L w x a q y b)
    (m : normal u x a q∈field l T) (room : Balanced u a x q)
    (n : N u x∉field l T) :
    ∃ D : Derivation ℚ (U u) (U u),(∀ z∈base l T,D z=0) ∧ D (N u x)=N u x ∧
      D (ld D (N u q))≠0 ∧ ld D (N u q)∉field l T := by
  obtain ⟨D,f,d⟩ := locate n
  have e := changing h g m room n f d
  exact ⟨D,f,d,e,fun p => e (deriv_zero_of_isAlgebraic (based D f) (mem_acl.mp (bridge.mpr p)))⟩

#print axioms changing
#print axioms moving
end
end SigmaPitch
