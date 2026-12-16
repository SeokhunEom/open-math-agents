import SigmaSparseLabels

/-! For a coordinate that avoids sublinear lists, a typical sample starts arbitrarily long increasing sequences in its class. -/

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
variable {u : Ultrafilter ℕ} {N x y : ℕ → ℕ}
variable {J K : Type} {c : ℕ → J} {v : ℕ → K}
variable {A B : Set ℕ} {S T : Finset ℕ} {n k : ℕ}
variable [DecidableEq J]

def Start (N x : ℕ → ℕ) (c : ℕ → J) (X : Set ℕ) (k i : ℕ) :=
  ∃ f : ℕ → ℕ, f 0=i ∧ (∀ j ≤ k,f j∈X ∧ N (f j)=N i ∧ c (f j)=c i) ∧
    ∀ j d,j<d → d≤ k → x (f j)<x (f d)

lemma extract (g : k<(S.image x).card) :
    ∃ f : ℕ → ℕ, (∀ j ≤ k, f j∈S) ∧ ∀ j d,j<d → d≤ k → x (f j)<x (f d) := by
  let V := S.image x
  let y := V.orderEmbOfFin rfl
  choose a h t using fun i : Fin V.card => mem_image.mp (V.orderEmbOfFin_mem rfl i)
  let b := fun j => if e : j < V.card then a ⟨j,e⟩ else 0
  have w (j) (l : j≤k) : b j∈S ∧ x (b j)=y ⟨j,l.trans_lt g⟩ := by
    rw [show b j=a ⟨j,l.trans_lt g⟩ from dite_eq_left _]
    exact ⟨h _,t _⟩
  refine ⟨b,fun j l => (w j l).1,?_⟩
  intro j d v s
  rw [(w j (v.le.trans s)).2,(w d s).2]
  exact y.strictMono v

theorem Few.start (w : Few u N c) (e : ¬Few u N x) (s : A∈u) (k : ℕ) :
    ∀ᶠ i in u,Start N x c A k i := by
  by_contra h
  have t := Ultrafilter.eventually_not.mpr h
  apply e
  apply w.refine (k:=k) (A:= A∩{i | ¬Start N x c A k i}) (inter_mem s (Ultrafilter.mem_coe.mp t))
  intro n b S g p
  by_contra! v
  obtain ⟨f,q,o⟩ := extract v
  have r (i) (hi : i≤k) := g (f i) (q i hi)
  have z := r 0 (Nat.zero_le _)
  exact z.1.2 ⟨f,rfl,fun i hi => ⟨(r i hi).1.1,(r i hi).2.trans z.2.symm,
    (p _ (q i hi)).trans (p _ (q 0 (Nat.zero_le _))).symm⟩,o⟩

#print axioms extract
#print axioms Few.start
end
end SigmaLabels
