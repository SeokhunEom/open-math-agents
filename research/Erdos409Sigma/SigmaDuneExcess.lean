import SigmaDuneAccount

/-! For sufficiently many independent rows the global estimate rules out any fixed positive gain. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}
open SigmaSum
open SigmaDouble (Columns prod_price shared_price expense area by_pairs vars along)
open SigmaVolumeModel SigmaRelativeBudget
variable [Fintype A] [Fintype I]
open SigmaVolumeTest
variable {s : ℕ → A → ℕ} {H : ℕ → ℝ} {δ : ℝ}
open SigmaDouble (lift liftprod)

theorem excess [Finite J] {f : I → J → Fin 2 → U u} {g : I → J → U u}
    (t : Tendsto H u atTop) (j : B+1 ≤ Fintype.card I * δ)
    (p : ∀ᶠ n in u,∀ j,0< s n j) (bnd : ∀ᶠ n in u,expense (s n) ≤ B*H n)
    (nf : ∀ i t k,f i t k≠0) (ng : ∀ i t,g i t≠0)
    (h : ∀ᶠ n in u,∀ i,Scores (f i) (g i) n (δ*H n))
    (b : Budget u H (join (SigmaUltralog.Z u s) f) (volume (SigmaUltralog.Z u s) g)) : False := by
  have c := estimate p nf ng h b (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨n,e,o,d,r⟩ := (bnd.and (c.and ((t.eventually (eventually_ge_atTop 0)).and
    (t.eventually (eventually_gt_atTop (2*charge ℚ ℚ)))))).exists
  linarith only [mul_le_mul_of_nonneg_right j d,o,e,r]

#print axioms excess
end
end SigmaDune
