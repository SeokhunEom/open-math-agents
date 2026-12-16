import SigmaReverseCount

/-! In a narrow chain at most two earlier bases fail to belong to the following triple field. -/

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

lemma jump (l : Tendsto N u atTop) (h : F≤constants l)
    (cl : ∀ x : U u,IsAlgebraic F x → x∈F)
    (s : ∀ᶠ i in u,Chain (N i) 4 (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j≤3,narrow u N A T j)
    (a : IsAlgebraic (firstTwo F (atIndex A 0) (atIndex T 0))
      (variableAt u (atIndex T 1))) :
    variableAt u (atIndex T 2)∈field F A T 0 ∧ field F A T 1 ≤ field F A T 0 := by
  have x := SigmaFrame.descend l h cl s b n a
  exact ⟨x,follows (F:=F) s x⟩

lemma shift_index (A : ℕ → ℕ → ℕ) (j i : ℕ) :
    atIndex (shift A j) i = atIndex A (j+i) := rfl

lemma shift_field (F : Subfield (U u)) (A T : ℕ → ℕ → ℕ) (j i : ℕ) :
    field F (shift A j) (shift T j) i = field F A T (j+i) := by
  simp only [field,shift_index,Nat.add_assoc]

lemma down (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) (m+3) (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j ≤ m+2,narrow u N A T j)
    (k : Small u N plain c)
    (a : IsAlgebraic (firstTwo (scalars l c) (atIndex A 0) (atIndex T 0))
      (variableAt u (atIndex T 1))) (j : ℕ) (p : j < m) :
    variableAt u (atIndex T (j+2))∈field (scalars l c) A T j ∧
    field (scalars l c) A T (j+1) ≤ field (scalars l c) A T j := by
  have t : ∀ᶠ i in u,Chain (N i) 4 (shift A j i) (shift T j i) :=
    s.mono fun _ w => ⟨fun i _ => w.1 (j+i) (by omega),fun i _ => w.2 (j+i) (by omega)⟩
  have w := (propagation l (le_tables k) SigmaLabels.closed s b n a j p.le).2
  have v := jump l (le_tables k) SigmaLabels.closed t (forward s b j (by omega))
    (fun i _ => n (j+i) (by omega))
  simp only [shift_field,shift_index,Nat.add_zero] at v
  exact v w

theorem at_most_two (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) (m+3) (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j ≤ m+2,narrow u N A T j)
    (k : Small u N plain c)
    (a : IsAlgebraic (firstTwo (scalars l c) (atIndex A 0) (atIndex T 0))
      (variableAt u (atIndex T 1))) :
    (lost (scalars l c) A T 0 m).card ≤ 2 := by
  have t : ∀ᶠ i in u,Chain (N i) 3 (shift A m i) (shift T m i) :=
    s.mono fun _ w => ⟨fun i _ => w.1 (m+i) (by omega),fun i _ => w.2 (m+i) (by omega)⟩
  have h : Broad u N (start (shift T m) (shift A m) 0) := forward s b m (by omega)
  have y : ∀ i≤2,narrow u N (shift A m) (shift T m) i := fun i _ => n (m+i) (by omega)
  have g := room l t h y
  have z := SigmaSharp.independent l t h (j:=0) (by decide) (y _ (by decide))
  have o := (SigmaRecover.district t y l).mono fun _ r => SigmaBranch.first r
  obtain ⟨P,Q,f⟩ := window l o h
  have w := begin_three (le_tables k) f (SigmaPlace.distinct o) z (y 1 (by decide)).2
  have p := grow (m:=m) (A:=A) (T:=T) (fun j e => (down l s b n k a j e).2)
    (fun j _ => (n j (by omega)).2) w 0 (Nat.zero_le _)
  have e := (propagation l (le_tables k) SigmaLabels.closed s b n a m le_rfl).1
  have v : field (scalars l c) A T 0 ≤
      (firstTwo (scalars l c) (atIndex A m) (atIndex T m)).acl := by
    rw [e]
    exact SigmaFrame.inside a
  have j := cap k g z v p
  by_contra! r
  have d := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 ≤ (lost (scalars l c) A T 0 m).card from r)
  omega

#print axioms jump
#print axioms shift_index
#print axioms shift_field
#print axioms down
#print axioms at_most_two
end
end SigmaReverse
