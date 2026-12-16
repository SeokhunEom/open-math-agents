import SigmaDoubleAccounts

/-! Choose any required number of independent copies after fixing the shared parameters. -/

namespace SigmaDouble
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
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}

abbrev column {R : Type} (g : I → Choice t) (x : ℕ → R) (n : ℕ) (i : I) :=
  x (index t (g i) n)

def permute : Columns A I → (I × Bool) ⊕ A :=
  Sum.elim Sum.inr (fun j => .inl (j.1,if j.2=0 then true else false))

lemma permute_injective : Function.Injective (permute (A:=A) (I:=I)) := by
  let inv : (I × Bool) ⊕ A → Columns A I := Sum.elim
    (fun p => .inr (p.1,if p.2 then 0 else 1)) Sum.inl
  have h : Function.LeftInverse inv permute := by
    rintro (i|⟨i,j⟩)
    · rfl
    fin_cases j <;> rfl
  exact h.injective

lemma Accounts.independent [Finite A] (p : Accounts e l s) (m : ℕ) :
    ∃ g : Fin m → Choice t,AlgebraicIndependent ℚ (source v s (column g a) (column g q)) := by
  obtain ⟨g,t'⟩ := copiesAt e.growth s (fun n => input a q ∘ witness (t n))
    p.ai (fun i => (e.uniform i).sparse) m
  refine ⟨g,?_⟩
  convert! t'.comp permute permute_injective using 1
  funext j
  rcases j with j|⟨i,j⟩
  · rfl
  fin_cases j <;> rfl

#print axioms permute_injective
#print axioms Accounts.independent
end
end SigmaDouble
