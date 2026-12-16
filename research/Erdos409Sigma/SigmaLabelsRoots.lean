import SigmaLabelsDetermined

/-! A finite choice of roots is determined on an ultrafilter. -/

namespace SigmaLabels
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
open SigmaTables (Broad constants plain atIndex)
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp Polynomial
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

lemma branch [Nonempty S] (h : Known u N c f)
    (B : R → Finset S) (b : ∀ t, (B t).card ≤ m) (j : ∀ᶠ i in u,g i ∈ B (f i)) :
    Known u N c g := by
  choose p hp using show ∀ t,∃ p : Fin m → S,∀ x∈B t,∃ k,p k=x by
    intro t
    have v : Fintype.card (B t) ≤ Fintype.card (Fin m) := by simpa using b t
    let i := Classical.choice (Function.Embedding.nonempty_of_card_le v)
    let w := Classical.arbitrary S
    refine ⟨Function.extend i Subtype.val (fun _ => w),?_⟩
    intro x a
    refine ⟨i ⟨x,a⟩,?_⟩
    exact i.injective.extend_apply _ _ _
  obtain ⟨k,e⟩ := Ultrafilter.eventually_exists_iff.mp (j.mono fun i t => hp _ _ t)
  exact (h.map fun a => p a k).congr e

lemma roots {P : ℕ → ℚ[X]} {t : ℕ → ℚ} (b : ∀ i,(P i).natDegree < m)
    (h : ∀ j,Known u N c (fun i => (P i).coeff j)) (e : ∀ᶠ i in u,P i ≠ 0)
    (z : ∀ᶠ i in u,(P i).IsRoot (t i)) : Known u N c t := by
  have a := tuple (v:=fun i (j : Fin m) => (P i).coeff j.val) (fun j => h j.val)
  have y : Known u N c P := by
    apply (a.map (fun v => ∑ j : Fin m,C (v j)*X^j.val)).congr
    filter_upwards with i
    rw [Fin.sum_univ_eq_sum_range (fun j => C ((P i).coeff j)*X^j) m]
    exact ((P i).as_sum_range_C_mul_X_pow' (b i)).symm
  let V := fun Q : ℚ[X] => if Q.natDegree < m then Q.roots.toFinset else ∅
  apply branch (m:=m) y V
  · intro Q
    unfold V
    split
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans (by omega))
    simp
  filter_upwards [e,z] with i hi hz
  simp only [V,b i,↓reduceIte,Multiset.mem_toFinset,mem_roots hi,hz]

#print axioms branch
#print axioms roots
end
end SigmaLabels
