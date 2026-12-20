import SigmaDuneBound

/-! Positive scores for all rows contradict logarithmic volume once shared parameters have been accounted for. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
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
open SigmaDouble (initial_a initial_q)
variable {a q w : I → U u} {M : U u} {f g : I → J → U u}
variable {d : Columns A I → Derivation ℚ (U u) (U u)}

theorem Frame.limit [Finite J] (h : Frame (SigmaUltralog.Z u s) M a q w f g d)
    (m : Tendsto H u atTop) (sm : ∀ i,vars (SigmaUltralog.Z u s) a q i∈small m)
    (mw : ∀ i,w i∈Hull (vars (SigmaUltralog.Z u s) a q))
    (mf : ∀ i j,f i j∈Hull (vars (SigmaUltralog.Z u s) a q))
    (nm : M≠0) (nw : ∀ i,w i≠0) (ng : ∀ i t,g i t≠0)
    (j : B+1 ≤ Fintype.card I * δ) (p : ∀ᶠ n in u,∀ j,0< s n j)
    (bnd : ∀ᶠ n in u,expense (s n) ≤ B*H n)
    (r : ∀ᶠ n in u,∀ i,Scores (rows a q w f i) (weights M a q w g i) n (δ*H n)) : False := by
  have x (i) : a i≠0 := h.coordinates.ai.ne_zero (.inr (i,0))
  have y (i) : q i≠0 := h.coordinates.ai.ne_zero (.inr (i,1))
  have b (i) := jac_nz nm (x i) (y i) (nw i) (ng i)
  exact excess m j p bnd (fun i => row_nz (x i) (y i) (nw i) (h.nonzero i)) b r
    (h.bound m sm mw mf b)

#print axioms Frame.limit
end
end SigmaDune
