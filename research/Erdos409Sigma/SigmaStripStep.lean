import SigmaStripTrail

/-! The last pair is independent over the entire preceding list. Its first entry differs from the original anchor by a subpower. -/

namespace SigmaStrip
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
variable {u v : Ultrafilter ℕ} {N q a x : ℕ → ℕ} {k : ℕ} {y : ℕ → List ℕ}
abbrev step (y : ℕ → List ℕ) := fun i => (y i).headD 0
abbrev rest (y : ℕ → List ℕ) := fun i => (y i).tail
abbrev key (x : ℕ → ℕ) (y : ℕ → List ℕ) := fun i => (x i,y i)

variable (t : Trail u v N q a x (k+1) y)
include t

lemma Trail.prev : Trail u v N q a x k (rest y) := by
  intro X hx e s
  filter_upwards [t X hx e s] with i hi
  rw [Along] at hi
  exact hi.1

lemma Trail.next : Tendsto (step y) v u := by
  intro X hx
  change ∀ᶠ i in v,step y i∈X
  filter_upwards [t X (Ultrafilter.mem_coe.mp hx) 1 ∅] with i hi
  rw [Along] at hi
  exact hi.2.1

lemma Trail.eq : ∀ᶠ i in v,N (x i)=N (step y i) := by
  filter_upwards [t Set.univ univ_mem 1 ∅] with i hi
  rw [Along] at hi
  exact hi.2.2.1

lemma Trail.skip : Avoid v (key x (rest y)) (q ∘ step y) (a ∘ step y) := by
  intro d w
  filter_upwards [t Set.univ univ_mem 1 {⟨d,w⟩}] with i hi
  rw [Along] at hi
  exact hi.2.2.2.2.2 ⟨d,w⟩ (mem_singleton_self _)

lemma Trail.gap (l : Tendsto (N ∘ x) v atTop) :
    Shift l (variableAt v (q ∘ x)) (variableAt v (q ∘ step y)) := by
  apply shift
  · filter_upwards [t Set.univ univ_mem 1 ∅] with i hi
    rw [Along] at hi
    exact hi.2.2.2.1
  intro d
  filter_upwards [t Set.univ univ_mem d ∅] with i hi
  rw [Along] at hi
  exact hi.2.2.2.2.1

omit t in
lemma Trail.root (s : Trail u v N q a x k y) : Tendsto x v u := by
  intro X hx
  exact (s X (Ultrafilter.mem_coe.mp hx) 1 ∅).mono fun _ z => z.start

omit t in
lemma suffix_le (v : Ultrafilter ℕ) (x : ℕ → ℕ) (y : ℕ → List ℕ) :
    fieldOf v (key x (rest y))≤ fieldOf v (key x y) := by
  rintro _ ⟨f,rfl⟩
  exact ⟨fun a => f (a.1,a.2.tail),rfl⟩

omit t in
lemma suffix_at (v : Ultrafilter ℕ) (x q : ℕ → ℕ) (y : ℕ → List ℕ) :
    variableAt v (q ∘ step y)∈fieldOf v (key x y) :=
  from_label v (key x y) (fun p => q (p.2.headD 0))

#print axioms Trail.prev
#print axioms Trail.next
#print axioms Trail.eq
#print axioms Trail.skip
#print axioms Trail.gap
#print axioms Trail.root
#print axioms suffix_le
#print axioms suffix_at
end
end SigmaStrip
