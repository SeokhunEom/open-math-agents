import SigmaReverseExtend
import SigmaReverseRich

/-! Every strict reverse extension doubles the number of independent entries. -/

namespace SigmaReverse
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}
open SigmaProjection (Slopes tuple)
open SigmaSurfaceDegree (array layers Index)
variable {k₀ : Fin 18} {j₀ : Bool}
open SigmaFrame (firstTwo three)
open SigmaCofactor (shift forward)
open SigmaLabels (Known scalars le_tables)
variable {F : Subfield (U u)} {j : ℕ}
open SigmaStateRules (onForm defined_over count cost many asState add_errors entries_eq margin)
open SigmaPlace (Window window liftFamily)
open SigmaSurfaceDegree (Tile)
open SigmaSurfaceRank (propagation restrict_pair)
variable {G H : IntermediateField F (U u)} {v : I → U u}

lemma mon_mem (h : variableAt u a∈G) (g : variableAt u q∈G) (t : Tile m) :
    SigmaProjection.mon (pair u a q) t ∈ G :=
  mul_mem (pow_mem h _) (pow_mem g _)

lemma Rich.mono (h : Rich l G a q k) (p : G≤H) : Rich l H a q k := by
  obtain ⟨x,y,I,f,L,d,c,m,b,t⟩ := h
  exact ⟨p x,p y,I,f,L,d,c,fun i => p (m i),b,t⟩

lemma Rich.double (h : Rich l G a q k) (p : G≤H)
    (w : variableAt u r∈H) (s : variableAt u r∉G) (n : near u N r) :
    Rich l H a q (2*k) := by
  obtain ⟨x,y,I,f,L,d,c,m,b,t⟩ := h
  let Z := fun (j : Bool × I) (i : ℕ) => (if j.1 then r i else 1)*L j.2 i
  have wt (j : Bool × I) : variableAt u (Z j)=liftFamily (variableAt u r) (fun i => variableAt u (L i)) j := by
    rcases j with ⟨(_|_),i⟩ <;> simp [Z,liftFamily,variableAt,Nat.cast_mul,←map_mul]
    rfl
  refine ⟨p x,p y,_,inferInstance,Z,1050+d,?_,?_,?_,?_⟩
  · simpa using Nat.mul_le_mul_left 2 c
  · intro j
    rw [wt]
    apply mul_mem _ (p (m _))
    split
    · exact w
    exact one_mem _
  · filter_upwards [b,height_bound l n,n] with i e z v
    intro j
    unfold Z
    rw [pow_add]
    exact Nat.mul_le_mul (by split;exact z;exact (Nat.succ_le_of_lt v.1).trans z) (e j.2)
  intro M
  have g := extend (t M) (G:=G) (fun j => mul_mem (m _) (mon_mem x y j.2)) s
  let e := Equiv.prodAssoc Bool I (Tile M)
  convert! g.comp e e.injective using 1
  funext j
  simp only [layer,wt,Function.comp_apply,e,Equiv.prodAssoc_apply,liftFamily,mul_assoc]

#print axioms mon_mem
#print axioms Rich.mono
#print axioms Rich.double
end
end SigmaReverse
