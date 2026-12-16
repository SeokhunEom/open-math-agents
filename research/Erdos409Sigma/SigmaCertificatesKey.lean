import SigmaCertificatesRoots

/-! Read new residues from the first pair and a bounded choice of roots. -/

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

abbrev Key := ℕ × ℕ × ℕ

def key (p a q : ℕ → ℕ) (i : ℕ) : Key := (p i,a i%p i,q i%p i)

lemma forget {f₁ : ℕ → I} (h : Small u N plain f₁) (c : ℕ → J) : Small u N c f₁ := by
  intro k
  obtain ⟨V,t,y⟩ := h k
  exact ⟨fun n _ => V n (),t.mono fun _ w _ => w (),y⟩

lemma known (p a q : ℕ → ℕ) : Small u N (key p a q) p :=
  table u N (key p a q) (fun _ j => j.1)

lemma known_a (p a q : ℕ → ℕ) : Small u N (key p a q) (rem a p) :=
  table u N (key p a q) (fun _ j => j.2.1)

lemma known_q (p a q : ℕ → ℕ) : Small u N (key p a q) (rem q p) :=
  table u N (key p a q) (fun _ j => j.2.2)

lemma Chart.known (h : Chart u N a q x) (b : ∀ᶠ i in u,(p i).Prime)
    (j : ∀ᶠ i in u,Good (h.P i) (p i) (a i) (q i) (x i)) :
    Small u N (key p a q) (rem x p) := by
  let V := fun (t : Family 2 × Key) => residues t.1 t.2.1 t.2.2.1 t.2.2.2
  have v := (forget h.few (key p a q)).pair (table u N (key p a q) (fun _ j => j))
  apply SigmaCell.select (n:=h.d) (v.map V)
  filter_upwards [b,j] with i m n
  exact ⟨good_root m n,(cardinal _ _ _ _).trans (h.degree i)⟩

#print axioms forget
#print axioms known
#print axioms known_a
#print axioms known_q
#print axioms Chart.known
end
end SigmaCertificates
