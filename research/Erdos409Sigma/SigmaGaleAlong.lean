import SigmaGaleMenu

/-! The two tests in all copies have the diagonal logarithmic derivatives required by the global budget. -/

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

lemma Model.along [LinearOrder I] (h : Model T X P φ z x D) (a : Charts T X Y B R W P)
    (b : ∀ j,φ j B∈Hull z) (r : ∀ j,φ j R∈Hull z) :
    Along D x (fun j t => φ j (pair Y W t)) (fun j t => φ j (rates X B W Y (P Y) t)) := by
  intro i j _ t
  have n : x j≠0 := h.coord.ai.ne_zero (.inr j)
  cases t
  · change ld (D (.inr i)) (φ j W)=φ j (X/(B*W))*ld (D (.inr i)) (x j)
    rw [ld,ld,h.move b r a.nb a.shift,dual h.coord,map_div₀,map_mul,h.values]
    simp only [div_eq_mul_inv,mul_inv]
    rw [show x j * ((φ j B)⁻¹ * (φ j W)⁻¹) * ((if i=j then 1 else 0) * (x j)⁻¹)=
      x j*(x j)⁻¹*((if i=j then 1 else 0)*(φ j B)⁻¹*(φ j W)⁻¹) by ring,
      mul_inv_cancel₀ n,one_mul]
  change ld (D (.inr i)) (φ j Y)=φ j (X*P Y/Y)*ld (D (.inr i)) (x j)
  rw [ld,ld,h.deriv a.mem,dual h.coord,map_div₀,map_mul,h.values]
  split
  · field_simp
  simp

#print axioms Model.along
end
end SigmaGale
