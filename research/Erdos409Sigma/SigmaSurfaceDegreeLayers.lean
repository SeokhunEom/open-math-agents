import SigmaSurfaceDegreeSavings

/-! Rule out eighteen independent layers of polynomially bounded integer observations over any two cheap coordinates. -/

namespace SigmaSurfaceDegree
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

def layer (x y : ℕ → ℕ) (L : Fin 18 → ℕ → ℕ) (i : ℕ) (s : Index m) :=
  L s.1 i * (x i^fst s.2 * y i^snd s.2)

lemma pricing {d : ℕ}
    (hx : ∀ᶠ i in u,x i ≤ base (N i)^1051)
    (hy : ∀ᶠ i in u,y i ≤ base (N i)^1051)
    (v : ∀ᶠ i in u,∀ j,L j i ≤ base (N i)^d) :
    ∀ᶠ i in u,∀ s : Index m,layer x y L i s ≤ base (N i)^fees d s := by
  filter_upwards [hx,hy,v] with i a b c
  intro s
  apply (Nat.mul_le_mul (c s.1)
    (Nat.mul_le_mul (Nat.pow_le_pow_left a (fst s.2)) (Nat.pow_le_pow_left b (snd s.2)))).trans_eq
  rw [←pow_add,←pow_mul,total,←pow_add]
  rfl

def array (u : Ultrafilter ℕ) (x y : ℕ → ℕ) (L : Fin 18 → ℕ → ℕ) (s : Index m) :=
  variableAt u (L s.1) * (variableAt u x^fst s.2 * variableAt u y^snd s.2)

lemma lift (s : Index m) : columns u (layer x y L) s=array u x y L s := by
  simp only [columns,array,layer,variableAt,Nat.cast_mul,Nat.cast_pow,←map_pow,←map_mul]
  rfl

theorem layers (g : Room l a q)
    (x₁ : variableAt u x∈belongs l a q) (y₁ : variableAt u y∈belongs l a q)
    (w : ∀ j,variableAt u (L j)∈belongs l a q)
    (hx : ∀ᶠ i in u,x i ≤ base (N i)^1051)
    (hy : ∀ᶠ i in u,y i ≤ base (N i)^1051)
    (v : ∀ᶠ i in u,∀ j,L j i ≤ base (N i)^d) :
    ¬LinearIndependent (constants l) (array (m:=d+1) u x y L) := by
  intro s
  have e : columns (ι:=Index (d+1)) u (layer x y L)=array u x y L := funext lift
  rw [←e] at s
  have z (j : Index (d+1)) : columns u (layer x y L) j∈belongs l a q := by
    rw [lift]
    exact mul_mem (w _) (mul_mem (pow_mem x₁ _) (pow_mem y₁ _))
  let _ : Nonempty (Index (d+1)) := ⟨0,⟨0,⟨0,by omega⟩⟩⟩
  exact (savings d (d+1) rfl).not_ge
    (SigmaPlaneDet.cost g z s (pricing hx hy v) (SigmaPlaneDet.cap (4*(d+1))))

#print axioms pricing
#print axioms lift
#print axioms layers
end
end SigmaSurfaceDegree
