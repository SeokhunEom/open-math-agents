import SigmaNewtonTrace

/-! A rational lift of a positive subpower gap gives a unit whose inverse preserves the height bound. -/

namespace SigmaNewton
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
open Polynomial SigmaGradeRing
variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : ℕ → ℕ → ℕ} {k : ℕ}

lemma tiny_gap (l : Tendsto N u atTop) {v : ℕ → ℕ} (n : ∀ᶠ i in u,0 < v i)
    (e : ∀ d : ℕ,∀ᶠ i in u,(v i)^d≤ N i) : variableAt u v∈Base l := by
  have t := SigmaStrip.shift (f:=fun _ => 0) (g:=v) l n (fun d => by simpa using e d)
  obtain ⟨w,g,h,b⟩ := t
  have z : variableAt u (fun _ => 0)=0 := by
    unfold variableAt
    simp only [Nat.cast_zero]
    exact map_zero (liftQ u)
  rw [z,sub_zero] at b
  rw [b,grade_zero.symm,variableAt,test]
  refine ⟨nat_mem l w,fun ε p => ?_⟩
  filter_upwards [g,h ε p] with i s a
  rw [Nat.cast_zero,zero_mul,sub_zero,log_nat s.ne']
  exact a

def Grid (u : Ultrafilter ℕ) (N p : ℕ → ℕ) (x : ℕ → ℕ → ℕ) :=
  ∀ j k : ℕ,j<k → ∃ v : ℕ → ℕ, (∀ᶠ i in u,0 < v i ∧ x j i+p i*v i=x k i) ∧
    ∀ d : ℕ,∀ᶠ i in u,(v i)^d≤ N i

lemma Grid.mesh (h : Grid u N p x) (l : Tendsto N u atTop) :
    Mesh (Bound l) (num l p) (num l ∘ x) := by
  intro i j t
  obtain ⟨v,a,b⟩ := h i j t
  have d := tiny_gap l (a.mono fun _ m => m.1) b
  have n : variableAt u v≠0 := mk_ne_zero.mpr (a.mono fun _ m => by exact_mod_cast m.1.ne')
  let w : regular l := ⟨(variableAt u v)⁻¹,(grade_zero.mpr (inv_mem d)).1⟩
  refine ⟨num l v,w,?_,?_,fun _ y => scalar (inv_mem d) y⟩
  · change num l (x j)-num l (x i)=_
    rw [sub_eq_iff_eq_add']
    simp only [num,←map_mul,←map_add]
    exact same l (a.mono fun _ m => by simp only [Pi.add_apply,Pi.mul_apply];exact_mod_cast m.2.symm)
  apply Subtype.ext
  rw [Subalgebra.coe_mul,num_val]
  exact mul_inv_cancel₀ n

lemma Grid.inj (h : Grid u N p x) (l : Tendsto N u atTop) (g : ∀ᶠ i in u,0 < p i) :
    Function.Injective (num l ∘ x) := by
  suffices z : ∀ i j,i < j → num l (x i)≠num l (x j) by
    exact fun i j e => le_antisymm (le_of_not_gt fun t => z j i t e.symm) (le_of_not_gt fun t => z i j t e)
  intro i j f e
  obtain ⟨v,a,_⟩ := h i j f
  have s := congrArg Subtype.val e
  rw [num_val,num_val] at s
  obtain ⟨k,m,q,n⟩ := (a.and (g.and (mk_eq_mk.mp s))).exists
  have r : x i k=x j k := by exact_mod_cast n
  have t := Nat.mul_pos q m.1
  omega

theorem Grid.graph (h : Grid u N p x) (l : Tendsto N u atTop)
    (w : ∀ᶠ i in u,N i≤ p i^k) (e : ∀ j, Grade l (variableAt u (y j)) 1)
    (a : Track u p x y (2*k)) :
    ∃ P : (regular l)[X],∀ i,num l (y i)=P.eval (num l (x i)) := by
  have m := h.mesh l
  have f : ∀ j,num l p ∣ num l (x j)-num l (x 0) := by
    rintro (_|j)
    · simp
    obtain ⟨b,_,z,_⟩ := m 0 (j+1) (by omega)
    exact ⟨b,z⟩
  apply interpolate (sub l) m (lift l a f) 1 _ (vanish l w)
  intro j
  rw [one_mul]
  change Grade l (num l (y j)).val 1
  rw [num_val]
  exact e j

#print axioms tiny_gap
#print axioms Grid.mesh
#print axioms Grid.inj
#print axioms Grid.graph
end
end SigmaNewton
