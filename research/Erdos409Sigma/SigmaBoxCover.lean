import SigmaBoxPrime

/-! The number of local planes is bounded by a power determined by the parameter count. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaLinear (Plane Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
variable {R S : ℕ → ℕ → Prop} {d₀ : ℕ} {w : ℕ → I → ℕ} {c₀ : I → ℕ → Prop}
variable {g₀ : ℕ}

abbrev Label (g₀ : ℕ) := Finset (Family g₀) × ℕ

def Valid (g₀ k C D n : ℕ) (z : (Label g₀)) :=
  degreeSum z.1≤ D ∧ z.2.Prime ∧ root g₀ k n< z.2 ∧ z.2≤ C*root g₀ k n

variable [Fintype I] {C D : ℕ}

lemma one (a : 1< root g₀ k n) (b : 2*limit g₀ k 5≤ root g₀ k n)
    (w : (Label g₀)) (h : Valid g₀ k C D n w) :
    ∃ S : Finset (Plane I),S.card≤ C^g₀*D^Fintype.card I*root g₀ k n^g₀ ∧
      (∀ V∈S,Works (limit g₀ k 5) (C*root g₀ k n) V) ∧
      ∀ x : I → ℤ,Box (n^5) x → GoodAt w.1 w.2 x → ∃ V∈S,rational x∈V := by
  obtain ⟨d,p,g,y⟩ := h
  obtain ⟨S,c,z,m⟩ := SigmaLinear.local_cover (h:=heightIndex g₀ k 5) (I:=I)
    w.1 p g b (Nat.lt_succ_self _)
  refine ⟨S,?_,?_,?_⟩
  · exact c.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left y g₀)
      (Nat.pow_le_pow_left d _)).trans_eq (by ring))
  · intro V i
    obtain ⟨q,t,l,e,f⟩ := z V i
    exact ⟨q,t,l,e.trans y,f⟩
  intro x t j
  apply m x _ j
  intro i
  exact (t i).trans (by exact_mod_cast SigmaLinear.scale g₀ k 5 n rfl a)

#print axioms one
end
end SigmaBox
