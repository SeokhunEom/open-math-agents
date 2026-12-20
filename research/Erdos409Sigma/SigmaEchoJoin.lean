import SigmaEchoResonance
import SigmaPitchDichotomy

/-! Encode two successive ultrafilters on the natural numbers by pairing their indices. -/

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

def together (v u : Ultrafilter ℕ) := v.bind fun i => u.map (Nat.pair i)

def join (x : ℕ → ℕ → A) (n : ℕ) := x (Nat.unpair n).1 (Nat.unpair n).2

lemma joined (x : ℕ → ℕ → A) (i j : ℕ) : join x (Nat.pair i j)=x i j := by
  simp only [join,Nat.unpair_pair]

lemma often {p : ℕ → Prop} :
    (∀ᶠ i in together v u,p i) ↔ ∀ᶠ j in v,∀ᶠ k in u,p (Nat.pair j k) := Iff.rfl

def lift (v : Ultrafilter ℕ) (x : ℕ → U u) : U (together v u) :=
  liftQ (together v u) (join (fun i => (x i).rep))

lemma pair_rep (v : Ultrafilter ℕ) (x : ℕ → U u) :
    ∀ᶠ i in v,∀ᶠ j in u,(lift v x).rep (Nat.pair i j)=(x i).rep j := by
  have g := often.mp (eventually_rep_mk (together v u) (join (fun i => (x i).rep)))
  simpa only [joined,lift,liftQ] using g

lemma same : lift v x=lift v z ↔ ∀ᶠ i in v,x i=z i := by
  unfold lift liftQ
  rw [mk_eq_mk,often]
  apply eventually_congr
  refine .of_forall fun i => ?_
  simp only [joined,←mk_eq_mk (u:=u) (F:=fun _ => ℚ),mk_rep]

def split (x : U (together v u)) (i : ℕ) := liftQ u (fun j => x.rep (Nat.pair i j))

lemma full (x : U (together v u)) : lift v (split x)=x := by
  unfold lift liftQ
  apply mk_eq_iff.mpr
  rw [often]
  refine .of_forall fun i => ?_
  simp only [joined]
  exact eventually_rep_mk ..

#print axioms joined
#print axioms often
#print axioms pair_rep
#print axioms same
#print axioms full
end
end SigmaEcho
