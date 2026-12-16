import SigmaSavingPack

/-! Use strictly positive integer parameters for the modulus, intercept and slopes, allowing zero affine coefficients. -/

namespace SigmaSaving
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
variable {lvl : ℕ → ℕ} {s : ℕ → A → ℕ} {q a : ℕ → I → ℕ → ℕ}
variable {D : ℕ} {Q B : ℕ → ℕ} {c : ℕ → Fin m → ℕ}

abbrev Params (m : ℕ) := Option (Option (Fin m))

def params (Q B : ℕ) (c : Fin m → ℕ) : Params m → ℕ
  | none => Q
  | some none => B+1
  | some (some i) => c i+1

abbrev data (Q B : ℕ → ℕ) (c : ℕ → Fin m → ℕ) (n : ℕ) := params (Q n) (B n) (c n)

lemma Pack.params_bounds {M Q B : ℕ} {c : Fin m → ℕ} {q a : I → ℕ → ℕ}
    (p : Pack D M Q B c q a) (j : Params m) : 0 < params Q B c j ∧ params Q B c j ≤ M := by
  rcases j with _|_|i
  · exact ⟨p.pos,p.le⟩
  · exact ⟨Nat.succ_pos _,p.intercept.trans_le p.le⟩
  exact ⟨Nat.succ_pos _,(p.coef i).trans_le p.le⟩

abbrev quotients (Q B : ℕ → ℕ) (c : ℕ → Fin m → ℕ) (q a : ℕ → I → ℕ → ℕ)
    (n : ℕ) (i : I) := quotient (Q n) (B n) (c n) (q n i) (a n i)

lemma row_quotients (e : ∀ n,Pack D (lvl n) (Q n) (B n) (c n) (q n) (a n))
    (h : ∀ i,Z u (data Q B c) i ∈ Hull (Z u s)) :
    Quotients (Z u s) (N u Q) (N u B) (Z u c) (Z u (starts q a))
      (Z u (quotients Q B c q a)) (Z u (input m q)) atStep := by
  refine ⟨N_ne u (fun n => (e n).pos),h none,shift_back (B:=B) (h (some none)),?_,?_⟩
  · intro i
    exact shift_back (B:=fun n => c n i) (h (some (some i)))
  intro i
  exact lift_affine u (Q:=Q) (B:=B) (X:=fun n => starts q a n i)
    (z:=fun n => quotients Q B c q a n i) (c:=c) (q:=fun n j => q n i j)
    (fun n => (e n).eq i)

#print axioms Pack.params_bounds
#print axioms row_quotients
end
end SigmaSaving
