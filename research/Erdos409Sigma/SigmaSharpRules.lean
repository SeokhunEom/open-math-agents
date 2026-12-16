import SigmaSharpRational

/-! Trivariate rational rules with a degree bound and a nonvanishing denominator. -/

namespace SigmaSharp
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
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {k m n d j : ℕ}
open SigmaTables (Broad plain constants atIndex)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ} {x y : U u}

abbrev Trivariate := MvPolynomial (Fin 3) ℚ
abbrev Rule := Trivariate × Trivariate

def Fits (m : ℕ) (F : Rule) :=
  F.1.totalDegree ≤ m ∧ F.2.totalDegree ≤ m

def Gives (F : Rule) (v : Fin 3 → ℚ) (x : ℚ) :=
  MvPolynomial.eval v F.2 ≠ 0 ∧ MvPolynomial.eval v F.1 = x * MvPolynomial.eval v F.2

def merge (F G : Rule) : Rule := (F.1*G.2 + G.1*F.2,F.2*G.2)
def times (F G : Rule) : Rule := (F.1*G.1,F.2*G.2)

variable {F G : Rule} {v : Fin 3 → ℚ} {p w : ℚ}

lemma Fits.up (h : Fits m F) (e : m≤n) : Fits n F := ⟨h.1.trans e,h.2.trans e⟩

lemma Fits.merge (a : Fits m F) (b : Fits n G) : Fits (m+n) (merge F G) := by
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_),?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add a.1 b.2)
  · rw [Nat.add_comm m]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add b.1 a.2)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add a.2 b.2)

lemma Fits.times (a : Fits m F) (b : Fits n G) : Fits (m+n) (times F G) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add a.1 b.1),
   (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add a.2 b.2)⟩

lemma Gives.merge (a : Gives F v p) (b : Gives G v w) : Gives (merge F G) v (p+w) := by
  simp only [Gives,SigmaSharp.merge,map_add,map_mul,a.2,b.2]
  exact ⟨mul_ne_zero a.1 b.1,by ring⟩

lemma Gives.times (a : Gives F v p) (b : Gives G v w) : Gives (times F G) v (p*w) := by
  simp only [Gives,SigmaSharp.times,map_mul,a.2,b.2]
  exact ⟨mul_ne_zero a.1 b.1,by ring⟩

lemma Gives.swap (a : Gives F v p) (b : p≠0) : Gives F.swap v p⁻¹ := by
  change MvPolynomial.eval v F.1≠0 ∧ MvPolynomial.eval v F.2 = p⁻¹ * MvPolynomial.eval v F.1
  rw [a.2,inv_mul_cancel_left₀ b]
  exact ⟨mul_ne_zero b a.1,rfl⟩

#print axioms Fits.merge
#print axioms Fits.times
#print axioms Gives.merge
#print axioms Gives.times
#print axioms Gives.swap
end
end SigmaSharp
