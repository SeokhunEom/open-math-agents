import SigmaCertificatesPrime

/-! Independent coordinates survive a prime residue label while preserving finitely many simple roots. -/

namespace SigmaCertificates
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

lemma Chart.frame (f : Chart u N a q x) (l : Tendsto N u atTop)
    (m : near u N x) (b : ∀ᶠ i in u,(p i).Prime)
    (v : ∀ᶠ i in u,floorP (N i)<p i)
    (g : ∀ᶠ i in u,Good (f.P i) (p i) (a i) (q i) (x i)) :
    Framed u N side (key p a q) p x :=
  ⟨f.known b g,scaled l m v⟩

lemma field_chart (l : Tendsto N u atTop)
    (a₁ : near u N a) (q₁ : near u N q)
    (x₁ : near u N x) (j : variableAt u x∈belongs l a q) :
    Nonempty (Chart u N a q x) :=
  chart (SigmaRecover.small_base l a₁) (SigmaRecover.small_base l q₁)
    (SigmaRecover.small_base l x₁) j

def Survives (l : Tendsto N u atTop) (a q p : ℕ → ℕ) :=
  AlgebraicIndependent (localField l (key p a q)) (pair u a q)

lemma survive (w : Walk a q r b z d₀ P Q) (g : Broad u N (plus q a))
    (a₁ : near u N a) (q₁ : near u N q)
    (b₁ : near u N b) (r₁ : near u N r)
    (c₁ : near u N d₀) (z₁ : near u N z)
    (h : Constraint u N R) :
    ∃ p : ℕ → ℕ,Survives l a q p ∧
      ∀ᶠ i in u,(p i).Prime ∧ floorP (N i)<p i ∧ R i (p i) := by
  obtain ⟨f⟩ := field_chart l a₁ q₁ b₁ w.b_mem
  obtain ⟨j⟩ := field_chart l a₁ q₁ r₁ w.next
  obtain ⟨s⟩ := field_chart l a₁ q₁ c₁ w.c_mem
  obtain ⟨t⟩ := field_chart l a₁ q₁ z₁ w.next'
  obtain ⟨p,e,v⟩ := choose_prime l a q
    (h.and (f.constraint.and (j.constraint.and (s.constraint.and t.constraint))))
  have k : ∀ᶠ i in u,(p i).Prime := v.mono fun _ b => b.1
  have d : ∀ᶠ i in u,floorP (N i)<p i := v.mono fun _ b => b.2.1
  refine ⟨p,?_,v.mono fun _ b => ⟨b.1,b.2.1,b.2.2.1⟩⟩
  have m : Scale u N side (key p a q) p := ⟨grow_side,k.mono fun _ i => i.pos,known p a q⟩
  exact SigmaCell.independent w m e g ⟨known_a p a q,scaled l a₁ d⟩
    ⟨known_q p a q,scaled l q₁ d⟩
    (f.frame l b₁ k d (v.mono fun _ b => b.2.2.2.1))
    (j.frame l r₁ k d (v.mono fun _ b => b.2.2.2.2.1))
    (s.frame l c₁ k d (v.mono fun _ b => b.2.2.2.2.2.1))
    (t.frame l z₁ k d (v.mono fun _ b => b.2.2.2.2.2.2))

#print axioms Chart.frame
#print axioms field_chart
#print axioms survive
end
end SigmaCertificates
