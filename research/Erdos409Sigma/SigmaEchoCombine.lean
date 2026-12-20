import SigmaEchoJoin

/-! Combining rational ultrafields along two samples is a surjective ring homomorphism. -/

namespace SigmaEcho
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
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (Flow ShortOrder box powers source output Resonance)
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}

lemma sampled (v u : Ultrafilter ℕ) (g : ℕ → ℕ → ℚ) :
    lift v (fun i => liftQ u (g i))=liftQ (together v u) (join g) := by
  unfold lift liftQ
  rw [mk_eq_mk,often]
  simp only [joined]
  exact .of_forall fun i => eventually_rep_mk ..

lemma present (x : ℕ → U u) : ∃ g : ℕ → ℕ → ℚ, x=fun i => liftQ u (g i) :=
  ⟨fun i => (x i).rep,funext fun i => (mk_rep (x i)).symm⟩

def combine (v u : Ultrafilter ℕ) : (ℕ → U u) →+* U (together v u) where
  toFun := lift v
  map_one' := by simpa only [Pi.one_apply,map_one,show join (1:ℕ → ℕ → ℚ)=1 from rfl] using! sampled v u 1
  map_mul' x y := by
    obtain ⟨g,rfl⟩ := present x
    obtain ⟨h,rfl⟩ := present y
    change lift v (fun i => liftQ u (g i) * liftQ u (h i)) = _ * _
    simp only [←map_mul,sampled]
    rfl
  map_zero' := by simpa only [Pi.zero_apply,map_zero,show join (0:ℕ → ℕ → ℚ)=0 from rfl] using! sampled v u 0
  map_add' x y := by
    obtain ⟨g,rfl⟩ := present x
    obtain ⟨h,rfl⟩ := present y
    change lift v (fun i => liftQ u (g i) + liftQ u (h i)) = _ + _
    simp only [←map_add,sampled]
    rfl

lemma compare : combine v u x=combine v u z ↔ ∀ᶠ i in v,x i=z i := same

lemma all (w : U (together v u)) : combine v u (split w)=w := full w

lemma number (v u : Ultrafilter ℕ) (q : ℕ → ℕ → ℕ) :
    combine v u (fun i => N u (q i))=N (together v u) (join q) :=
  sampled v u (fun i j => (q i j:ℚ))

#print axioms sampled
#print axioms combine
#print axioms compare
#print axioms all
#print axioms number
end
end SigmaEcho
