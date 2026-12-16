import SigmaTablesBranch

/-! A bounded degree polynomial with readable coefficients has only a subpower list of roots. -/

namespace SigmaTables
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
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u} {I J R S : Type} {k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}
open Polynomial

lemma polynomials {P : ℕ → ℚ[X]} (b : ∀ i,(P i).natDegree < m)
    (h : ∀ j,Small u N c (fun i => (P i).coeff j)) : Small u N c P := by
  let v := fun i (j : Fin m) => (P i).coeff j.val
  have a : Small u N c v := SigmaLookup.tuple fun j => h j.val
  apply (a.map (fun t => ∑ j : Fin m,C (t j)*X^j.val)).congr
  filter_upwards with i
  unfold v
  rw [Fin.sum_univ_eq_sum_range (fun j => C ((P i).coeff j)*X^j) m]
  exact ((P i).as_sum_range_C_mul_X_pow' (b i)).symm

lemma roots {P : ℕ → ℚ[X]} {t : ℕ → ℚ} (b : ∀ i,(P i).natDegree < m)
    (h : ∀ j,Small u N c (fun i => (P i).coeff j)) (e : ∀ᶠ i in u,P i ≠ 0)
    (z : ∀ᶠ i in u,(P i).IsRoot (t i)) : Small u N c t := by
  let F := fun (_ : ℕ) (Q : ℚ[X]) => if Q.natDegree < m then Q.roots.toFinset else ∅
  apply branch (polynomials b h) F
  · intro k _
    filter_upwards [eventually_ge_atTop (m^k)] with n hn
    intro Q
    apply le_trans _ hn
    apply Nat.pow_le_pow_left
    unfold F
    split
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans (by omega))
    simp
  filter_upwards [e,z] with i hi hz
  simp only [F,b i,↓reduceIte,Multiset.mem_toFinset,mem_roots hi,hz]

#print axioms polynomials
#print axioms roots
end
end SigmaTables
