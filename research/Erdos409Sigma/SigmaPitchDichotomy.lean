import SigmaPitchBand

/-! At the scale of the three primes, each unresolved split has a nonconstant slope. -/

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
open SigmaSpin (level threshold Band)
variable {M : ℕ → ℕ}

def Tight (u : Ultrafilter ℕ) (M a x q : ℕ → ℕ) :=
  (∀ᶠ i in u,M i≤ a i) ∧ ∀ k : ℕ,∀ᶠ i in u,
    a i^(k+1)≤ M i^(k+2) ∧ x i^(k+1)≤ M i^(k+2) ∧ q i^(k+1)≤ M i^(k+2)

lemma balanced (h : Scale w u V L r) (g : pairs u V L w x a q y b)
    (k : Tight u (L ∘ V) a x q) (l : Tendsto V u atTop) : Balanced u a x q := by
  intro s
  have e := (limit l (M:=L ∘ V) h.low).eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((max 4 (threshold (s:ℂ)))^(level s+1))))
  filter_upwards [k.1,k.2 (level s),g,e] with i d f p t
  exact room t p.xa.symm p.qa.symm p.qx.symm d p.low.le p.lowq.le f.1 f.2.1 f.2.2

theorem dichotomy (h : Saturated w l L T) (e : Scale w u V L r)
    (g : pairs u V L w x a q y b) (k : Tight u (L ∘ V) a x q)
    (m : normal u x a q∈field l T) :
    (N u x∈field l T ∧ N u a∈field l T ∧ N u q∈field l T ∧ N u b*(N u y)^2∈field l T) ∨
    (N u x∉field l T ∧ N u a∉field l T ∧ N u q∉field l T ∧
      (∀ s : ℚ,chord s (N u x) (N u q)∉field l T) ∧
      ∃ D : Derivation ℚ (U u) (U u),(∀ z∈base l T,D z=0) ∧ D (N u x)=N u x ∧
        D (ld D (N u q))≠0 ∧ ld D (N u q)∉field l T) := by
  have v := balanced e g k l
  obtain ⟨_,_,_,p,t⟩ := SigmaAccord.triple h.previous g m
  by_cases j : N u x∈field l T
  · have b := t.mp (p.mp j)
    exact .inl ⟨j,p.mp j,b,(SigmaAccord.finish g m j b).2⟩
  exact .inr ⟨j,mt p.mpr j,mt (p.trans t).mpr j,
    fun s w => j (complete h g m (v s) w).1,moving h g m v j⟩

#print axioms balanced
#print axioms dichotomy
end
end SigmaPitch
