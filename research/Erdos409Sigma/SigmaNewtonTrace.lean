import SigmaNewtonLift

/-! Integer congruences on a varying packet induce the required approximation in the regular ring. -/

namespace SigmaNewton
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
open Polynomial SigmaGradeRing
variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : ℕ → ℕ → ℕ} {k : ℕ}

def num (l : Tendsto N u atTop) (t : ℕ → ℕ) : regular l := integer l (fun i => (t i:ℤ))

lemma num_val (l : Tendsto N u atTop) (t : ℕ → ℕ) :
    (num l t).val=variableAt u t := by
  change liftQ u (fun i => ((t i:ℤ):ℚ))=_
  simp only [Int.cast_natCast]
  rfl

def Track (u : Ultrafilter ℕ) (p : ℕ → ℕ) (x y : ℕ → ℕ → ℕ) (k : ℕ) :=
  ∃ F : ℕ → ℤ[X], ∀ j,∀ᶠ i in u,
    (F i).eval (x j i) ≡ (y j i:ℤ) [ZMOD (p i:ℤ)^k]

lemma lift (l : Tendsto N u atTop) (h : Track u p x y k)
    (g : ∀ i,num l p ∣ num l (x i)-num l (x 0)) :
    Approx k (num l p) (num l ∘ x) (num l ∘ y) := by
  obtain ⟨F,f⟩ := h
  let t := fun j i => (x j i:ℤ)
  obtain ⟨P,r⟩ := truncate l t (num l p) g k F
  refine ⟨P,fun j => ?_⟩
  have a : (num l p)^k ∣ num l (y j)-integer l (applyAt F (t j)) := by
    rw [num,num,←map_pow,←map_sub]
    apply divides
    filter_upwards [f j] with i b
    exact Int.modEq_iff_dvd.mp b
  have m := dvd_add a (r j)
  rw [sub_add_sub_cancel] at m
  exact m

def Bound (l : Tendsto N u atTop) (a : regular l) := Grade l a.val 1

lemma sub (l : Tendsto N u atTop) (a b : regular l) (s : Bound l a) (t : Bound l b) :
    Bound l (a-b) := smaller s t

lemma vanish (l : Tendsto N u atTop) (m : ∀ᶠ i in u,N i ≤ p i^k)
    (z : regular l) (h : Bound l (1*(num l p)^(2*k)*z)) : z=0 := by
  let w := fun i => p i^k
  have eq : variableAt u w=(variableAt u p)^k := by
    rw [variableAt,variableAt,←map_pow]
    congr 1
    funext i
    rw [Pi.pow_apply]
    exact Nat.cast_pow _ _
  have f : Grade l (variableAt u w*(variableAt u w*z.val)) 1 := by
    rw [←mul_assoc,←sq,eq,←pow_mul,mul_comm k]
    simpa only [Bound,one_mul,Subalgebra.coe_mul,Subalgebra.coe_pow,num_val] using h
  have i : variableAt u w∈regular l := nat_mem l _
  have j := grade_zero.mp (lower (m:=0) f (mul_mem i z.property) m)
  by_contra n
  have nz : z.val≠0 := fun e => n (Subtype.ext e)
  have t := mul_mem z.property (grade_zero.mpr (inv_mem j)).1
  rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ nz,one_mul] at t
  exact (large l m).2 t

#print axioms num_val
#print axioms lift
#print axioms sub
#print axioms vanish
end
end SigmaNewton
