import SigmaPlaceCuts

/-! Select one worst list at each level when no uniform power saving holds. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
variable {I J : Type} {R : ℕ → I → J → Prop}
open SigmaCofactor (compact SmallLists)

def obstruction (R : ℕ → I → J → Prop) (n k : ℕ) (V : Finset J) :=
  V.card^k ≤ n ∧ ¬ ∃ E : Finset I,E.card^(k+1) ≤ n^k ∧
    ∀ i,(∃ j∈V,R n i j) → i∈E

def saving (R : ℕ → I → J → Prop) :=
  ∃ d : ℕ,0<d ∧ ∀ᶠ n : ℕ in atTop,∀ V : Finset J,V.card^d ≤ n →
    ∃ E : Finset I,E.card^(d+1) ≤ n^d ∧ ∀ i,(∃ j∈V,R n i j) → i∈E

def chosen (V : ℕ → Finset J) (R : ℕ → I → J → Prop) (n k : ℕ) (x : I) :=
  (V n).card^k ≤ n ∧ ∃ j∈V n,R n x j

lemma raise {k d n : ℕ} (h : k ≤ d) (p : 0<n) (t : i^d≤n) : i^k≤n := by
  by_cases v : i=0
  · exact (pow_le_one₀ (by omega) (show i≤1 by omega)).trans p
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero v) h).trans t

lemma select_lists (s : ¬saving R) :
    ∃ V : ℕ → Finset J, ¬SmallLists (chosen V R) := by
  let bad := fun n k => ∃ V,obstruction R n k V
  let top := fun n => Nat.findGreatest (bad n) n
  let V := fun n => if e : bad n (top n) then e.choose else ∅
  refine ⟨V,?_⟩
  rintro ⟨d,p,t⟩
  apply s
  refine ⟨d,p,?_⟩
  filter_upwards [t,eventually_ge_atTop d] with n h m
  intro W w
  by_contra f
  have b : bad n d := ⟨W,w,f⟩
  have z : bad n (top n) := Nat.findGreatest_spec m b
  have a : d≤top n := Nat.le_findGreatest m b
  have q : obstruction R n (top n) (V n) := by
    dsimp only [V]
    rw [dite_eq_left z]
    exact z.choose_spec
  obtain ⟨E,u,j⟩ := h
  have l := p.trans_le m
  exact q.2 ⟨E,SigmaPrefixList.relax (m:=d+1) (k:=top n+1) l (by omega) u (by omega),
    fun i y => j i ⟨raise a l q.1,y⟩⟩

#print axioms raise
#print axioms select_lists
end
end SigmaPlace
