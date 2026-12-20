import SigmaDuneFormula

/-! Apply the logarithmic determinant budget to all possible menus. -/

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

theorem Frame.bound [Finite J] {s : A → U u} (h : Frame s M a q w f g d) (m : Tendsto H u atTop)
    (sm : ∀ i,vars s a q i∈small m)
    (mw : ∀ i,w i∈Hull (vars s a q)) (mf : ∀ i j,f i j∈Hull (vars s a q))
    (ng : ∀ i t,weights M a q w g i t≠0) :
    Budget u H (join s (rows a q w f)) (volume s (weights M a q w g)) := by
  have mem : ∀ t j,join s (rows a q w f) t j∈Hull (vars s a q) := by
    rintro t (j|⟨i,k⟩)
    · exact SigmaDouble.inside s a q (SigmaVolumeModel.axis s j)
    change row (a i) (q i) (w i) (f i) (t i) k∈_
    revert k
    rw [Fin.forall_fin_two]
    cases t i with
    | none => exact ⟨mw i,initial_q _ _ _ _⟩
    | some j => exact ⟨initial_a _ _ _ _,mf i j⟩
  rw [←show (fun t => logdet d (join s (rows a q w f) t))=volume s (weights M a q w g) from
    funext h.formula]
  apply h.coordinates.budget m sm mem
  intro t
  apply logged.mp
  rw [h.formula,volume]
  exact mul_ne_zero (inv_ne_zero (prod_ne_zero_iff.mpr fun j _ => h.coordinates.ai.ne_zero (.inl j)))
    (prod_ne_zero_iff.mpr fun i _ => ng i _)

#print axioms Frame.bound
end
end SigmaDune
