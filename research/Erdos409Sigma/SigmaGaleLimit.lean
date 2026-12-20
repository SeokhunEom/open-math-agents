import SigmaGalePull

/-! Independent copies contradict positive benefits when their total exceeds the shared cost. -/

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

theorem limit [Fintype A] [Fintype I] [LinearOrder I] {L : ℕ → ℕ} {C : ℝ}
    (l : Tendsto L v atTop) (h : Model T X P φ z x D) (a : Charts T X Y B R W P)
    (b : ∀ j,φ j B∈Hull z) (r : ∀ j,φ j R∈Hull z)
    (sm : ∀ j,Sum.elim z x j∈small (rate_top l))
    (cost : ∀ᶠ n in v,(∑ j,SigmaUltralog.cost ((z j).rep n))≤ C*rate L n)
    (j : C+1≤ Fintype.card I * ε)
    (f : ∀ i,Benefit L (φ i ∘ pair Y W) (φ i ∘ rates X B W Y (P Y)) ε) : False := by
  have g := SigmaIncline.estimate (rate_top l) h.coord sm (h.menu a b r)
    (fun i t => (map_ne_zero_iff _ (φ i).injective).mpr (a.nonzero t).1)
    (fun i t => (map_ne_zero_iff (φ i) (φ i).injective).mpr (a.nonzero t).2)
    (h.along a b r) (show (0:ℝ)<1/2 by norm_num)
  have t := rate_top l
  obtain ⟨n,e,v₁,o,d,w⟩ := (cost.and ((eventually_all.mpr f).and (g.and
    ((t.eventually (eventually_ge_atTop 0)).and (t.eventually (eventually_gt_atTop (2*charge ℚ ℚ))))))).exists
  choose f₀ m p using v₁
  have y := sum_le_sum (s:=univ) fun i _ => m i
  rw [sum_const,card_univ,nsmul_eq_mul] at y
  linarith only [o f₀ p,e,w,y,mul_le_mul_of_nonneg_right j d]

#print axioms limit
end
end SigmaGale
