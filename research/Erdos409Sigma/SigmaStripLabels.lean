import SigmaStripWindow

/-! Algebraic independence over the information in an earlier sample, with no bound on the number of labels. -/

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
open SigmaGenericPair (pair column column_lift atPoint)
open SigmaMoving (monoValue)
variable {u : Ultrafilter ℕ} {J I : Type} {c : ℕ → J}
variable {q a : ℕ → ℕ} {B : IntermediateField ℚ (U u)} {n : ℕ}

def fieldOf (u : Ultrafilter ℕ) (c : ℕ → J) : IntermediateField ℚ (U u) where
  carrier := {x | ∃ w : J → ℚ, liftQ u (w ∘ c) = x}
  algebraMap_mem' := by
    intro t
    refine ⟨fun _ => t,?_⟩
    change liftQ u (algebraMap ℚ (ℕ → ℚ) t) = _
    simp
  add_mem' := by
    rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨s+t,map_add (liftQ u) (s ∘ c) (t ∘ c)⟩
  mul_mem' := by
    rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨s*t,map_mul (liftQ u) (s ∘ c) (t ∘ c)⟩
  inv_mem' := by
    rintro _ ⟨s,rfl⟩
    exact ⟨s⁻¹,mk_inv (s ∘ c)⟩

lemma from_label (u : Ultrafilter ℕ) (c : ℕ → J) (f : J → ℕ) :
    variableAt u (f ∘ c)∈fieldOf u c := ⟨fun j => (f j:ℚ),rfl⟩

abbrev Weights (n : ℕ) := Fin n × Fin n → ℚ

def Avoid (u : Ultrafilter ℕ) (c : ℕ → J) (q a : ℕ → ℕ) :=
  ∀ n (w : J → Weights n), ∀ᶠ i in u,
    w (c i) ≠ 0 → atPoint (w (c i)) (q i,a i) ≠ 0

lemma Avoid.columns (s : Avoid u c q a) (m : B ≤ fieldOf u c) (n : ℕ) :
    LinearIndependent B (column (n:=n) u q a) := by
  rw [Fintype.linearIndependent_iff]
  intro v e t
  choose w hw using fun j => (show ∃ f : J → ℚ, liftQ u (f ∘ c) = (v j : U u) from m (v j).property)
  let z := fun i j => w j i
  have aux (j) : v j • column u q a j =
      liftQ u ((fun i => (monoValue (q i,a i) j:ℚ)) * (w j ∘ c)) := by
    rw [map_mul,←column_lift,hw,mul_comm]
    rfl
  have k : liftQ u (fun i => atPoint (z (c i)) (q i,a i)) = 0 := by
    simp_rw [aux] at e
    rw [←map_sum] at e
    refine Eq.trans (congrArg _ ?_) e
    funext i
    rw [Finset.sum_apply]
    rfl
  apply Subtype.ext
  rw [←hw,show ((0:B):U u) = 0 from rfl,←map_zero (liftQ u)]
  rw [←map_zero (liftQ u)] at k
  apply mk_eq_mk.mpr
  filter_upwards [s n z,mk_eq_mk.mp k] with i h y
  have r : z (c i) = 0 := Classical.byContradiction fun f => h f y
  exact congrFun r t

theorem Avoid.ai (s : Avoid u c q a) (m : B ≤ fieldOf u c) :
    AlgebraicIndependent B (pair u q a) := by
  rw [IntermediateField.ai_iff_li_monomials,linearIndependent_iff_finset_linearIndependent]
  intro t
  let n := t.sup (fun e => max (e true) (e false))+1
  have lt (e : t) : max (e.val true) (e.val false)< n :=
    Nat.lt_succ_of_le (le_sup (f := fun w => max (w true) (w false)) e.property)
  let f : t → Fin n × Fin n := fun e =>
    (⟨e.val true,lt_of_le_of_lt (le_max_left ..) (lt e)⟩,
     ⟨e.val false,lt_of_le_of_lt (le_max_right ..) (lt e)⟩)
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext i
    cases i
    · exact congrArg (fun z : Fin n × Fin n => z.2.val) h
    · exact congrArg (fun z : Fin n × Fin n => z.1.val) h
  convert (s.columns m n).comp f inj using 1
  funext m
  rw [Function.comp_apply,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  rfl

#print axioms from_label
#print axioms Avoid.columns
#print axioms Avoid.ai
end
end SigmaStrip
