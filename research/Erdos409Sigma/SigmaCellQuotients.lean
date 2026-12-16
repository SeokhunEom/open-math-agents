import SigmaCellSecond

/-! Rescale all entries of a residue class by one common modulus. -/

namespace SigmaCell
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
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}

abbrev quot (x p : ℕ → ℕ) := fun i => x i/p i
abbrev rem (x p : ℕ → ℕ) := fun i => x i%p i

structure Scale (u : Ultrafilter ℕ) (N B : ℕ → ℕ) (c : ℕ → J) (p : ℕ → ℕ) : Prop where
  large : Tendsto B atTop atTop
  pos : ∀ᶠ i in u,0<p i
  known : Small u N c p

structure Framed (u : Ultrafilter ℕ) (N B : ℕ → ℕ) (c : ℕ → J) (p x : ℕ → ℕ) : Prop where
  residue : Small u N c (rem x p)
  size : ∀ᶠ i in u,quot x p i ≤ B (N i)^42

lemma Rich.quotient (h : Scale u N B c p) (v : Framed u N B c p x) (r : Rich u N B c x) :
    Rich u N B c (quot x p) := by
  intro K t e m
  apply r t e
  have k := (append v.residue t).pair ((append h.known t).pair m)
  apply (k.map (fun z => z.1+z.2.1*z.2.2)).congr
  exact .of_forall fun _ => Nat.mod_add_div _ _

lemma Framed.deriv (h : Scale u N B c p) (v : Framed u N B c p x)
    (D : Tangent l c) :
    D (variableAt u x)=variableAt u p * D (variableAt u (quot x p)) := by
  have z : variableAt u x=variableAt u (rem x p)+variableAt u p*variableAt u (quot x p) := by
    unfold variableAt
    rw [←map_mul,←map_add]
    apply mk_eq_mk.mpr
    refine .of_forall fun i => ?_
    simp only [Pi.add_apply,Pi.mul_apply,rem,quot,←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div]
  have s : D (variableAt u p)=0 := D.map_algebraMap ⟨variableAt u p,(read_nat l).mpr h.known⟩
  have t : D (variableAt u (rem x p))=0 := D.map_algebraMap ⟨variableAt u (rem x p),(read_nat l).mpr v.residue⟩
  rw [z,map_add,Derivation.leibniz,s,t,smul_zero,add_zero,zero_add,smul_eq_mul]

#print axioms Rich.quotient
#print axioms Framed.deriv
end
end SigmaCell
