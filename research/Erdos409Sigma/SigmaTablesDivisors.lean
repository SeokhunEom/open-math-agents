import SigmaTablesConstants

/-! Subpower tables of polynomial size integers are closed under divisors and products. -/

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

def listed (u : Ultrafilter ℕ) (N : ℕ → ℕ) (q : ℕ → ℕ) :=
  Small u N plain q ∧ ∃ m : ℕ,∀ᶠ i in u,q i ≤ N i^m

lemma listed.congr (e : listed u N q) (h : q =ᶠ[u] a) : listed u N a := by
  obtain ⟨m,z⟩ := e.2
  exact ⟨e.1.congr h,m,by filter_upwards [h,z] with i i₁ i₂; rwa [←i₁]⟩

lemma listed.dvd (e : listed u N q) (d : ∀ᶠ i in u,a i ∣ q i) (p : ∀ᶠ i in u,0<q i) :
    listed u N a := by
  obtain ⟨m,z⟩ := e.2
  refine ⟨?_,m,?_⟩
  · let F := fun n t : ℕ => if t ≤ n^m then t.divisors else ∅
    apply branch e.1 F
    · intro k pk
      filter_upwards [SigmaLattice.divisors m k pk] with n hn
      intro t
      unfold F
      split
      · exact hn t (by assumption)
      simp [zero_pow pk.ne']
    filter_upwards [p,z,d] with i h a₁ a₂
    simp only [F,a₁,↓reduceIte,Nat.mem_divisors]
    exact ⟨a₂,h.ne'⟩
  filter_upwards [p,z,d] with i h a₁ a₂ using (Nat.le_of_dvd h a₂).trans a₁

lemma listed.mul (e : listed u N q) (d : listed u N a) :
    listed u N (fun i => q i*a i) := by
  obtain ⟨m,z⟩ := e.2
  obtain ⟨n,w⟩ := d.2
  refine ⟨(e.1.pair d.1).map fun t => t.1*t.2,m+n,?_⟩
  filter_upwards [z,w] with i a b
  rw [pow_add]
  exact Nat.mul_le_mul a b

#print axioms listed.congr
#print axioms listed.dvd
#print axioms listed.mul
end
end SigmaTables
