import SigmaGaleRates

/-! Two tests compare the shifted input and the function whose derivative is being measured. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {V a m w : ℕ → ℕ} {l : Tendsto V u atTop}
variable {I J A : Type} {T : Set (U u)} {s : ℕ → A → ℕ}
variable {c : ℕ → J} {f : ℕ → Fin 1 → ℕ} {d k : ℕ}
variable {X Y : U u} {ε : ℝ}
variable {r : ℕ → ℕ} {t : ℕ → Sample}
open SigmaRank (ld)
open SigmaIncline (Admits Along)
open SigmaDouble (closureOf)
variable {P : Derivation ℚ (U u) (U u)}
variable {e : Samples u v V (single a) T t}
variable {g : I → Choice t}
variable {z : A → U v} {x : I → U v} {D : A ⊕ I → Derivation ℚ (U v) (U v)}
variable {φ : I → U u →+* U v} {R B W : U u}

def pair (Y W : U u) (b : Bool) := if b then Y else W

def rates (X B W Y Z : U u) (b : Bool) := if b then X*Z/Y else X/(B*W)

structure Charts (T : Set (U u)) (X Y B R W : U u) (P : Derivation ℚ (U u) (U u)) : Prop where
  fix : ∀ t∈T,P t=0
  axis : P X=1
  mem : Y∈closureOf (insert X T)
  shift : B*W=X+R
  nx : X≠0
  ny : Y≠0
  deriv : P Y≠0
  nb : B≠0
  nw : W≠0

lemma Charts.nonzero (h : Charts T X Y B R W P) (b) :
    pair Y W b≠0 ∧ rates X B W Y (P Y) b≠0 := by
  cases b <;> simp [pair,rates,h.nx,h.ny,h.deriv,h.nb,h.nw]

lemma Model.menu (h : Model T X P φ z x D) (u₀ : Charts T X Y B R W P)
    (b : ∀ j,φ j B∈Hull z) (r : ∀ j,φ j R∈Hull z) (j t) :
    φ j (pair Y W t)∈Hull (Sum.elim z x) := by
  cases t
  · have w := (eq_div_iff u₀.nb).mpr ((mul_comm _ _).trans u₀.shift)
    change φ j W∈_
    rw [w,map_div₀,map_add,h.values]
    exact div_mem (add_mem (axis (Sum.elim z x) (.inr j)) (inside _ _ (r j))) (inside _ _ (b j))
  exact h.mem u₀.mem _

#print axioms pair
#print axioms rates
#print axioms Charts
#print axioms Charts.nonzero
#print axioms Model.menu
end
end SigmaGale
