import SigmaGaleMotion

/-! Each coordinate acts on its own copy through the prescribed derivation and fixes the other copies. -/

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

variable [DecidableEq I]

lemma dual (c : Coordinates (Sum.elim z x) D) (i j : I) :
    D (.inr i) (x j)=if i=j then 1 else 0 := by
  simpa using c.dual (.inr i) (.inr j)

lemma Model.deriv (h : Model T X P φ z x D) (y : Y∈closureOf (insert X T)) (i j : I) :
    D (.inr i) (φ j Y)=if i=j then φ j (P Y) else 0 := by
  split
  · subst j
    apply SigmaDouble.commute _ _ _ y
    rintro t (rfl|p)
    · rw [h.values,h.unit,map_one,dual h.coord,ite_eq_left rfl]
    rw [SigmaGale.fixed h.coord _ (h.shared i _ p),h.fixed _ p,map_zero]
  rename_i e
  apply SigmaDouble.fixed _ _ y
  rintro t (rfl|p)
  · rw [h.values,dual h.coord,ite_eq_right e]
  exact SigmaGale.fixed h.coord _ (h.shared _ _ p)

lemma Model.move (h : Model T X P φ z x D)
    (b : ∀ j,φ j B∈Hull z) (r : ∀ j,φ j R∈Hull z) (n : B≠0) (e : B*W=X+R) (i j : I) :
    D (.inr i) (φ j W)=(if i=j then 1 else 0)/φ j B := by
  have t := congrArg (D (.inr i)) (congrArg (φ j) e)
  rw [map_mul,map_add,h.values,Derivation.leibniz,map_add,SigmaGale.fixed h.coord _ (b j),
    SigmaGale.fixed h.coord _ (r j),dual h.coord] at t
  simp only [smul_eq_mul,mul_zero,add_zero] at t
  exact (eq_div_iff ((map_ne_zero_iff _ (φ j).injective).mpr n)).mpr ((mul_comm _ _).trans t)

#print axioms dual
#print axioms Model.deriv
#print axioms Model.move
end
end SigmaGale
