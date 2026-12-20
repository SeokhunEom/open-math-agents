import SigmaFoamIdentity

/-! Read any integral element of the single-parameter field with a listed rational polynomial having bounded denominators. -/

namespace SigmaFoam
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaGale (Axis AtMost evaluates)
open SigmaDenominators (regular mem_regular nat_mem)
open SigmaHeavy (Rough)
open SigmaIntegralPaths (Whole Models)
open Polynomial
variable {u : Ultrafilter ℕ} {V a q r x b m y z : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)}
variable {f : Polynomial (constantField l)} {W : U u} {k n d : ℕ}
variable {F G H : ℕ → ℚ[X]} {J : ℕ → ℤ[X]}

structure Family (u : Ultrafilter ℕ) (V a x : ℕ → ℕ) (F : ℕ → ℚ[X]) : Prop where
  small : Small u V plain F
  degree : ∃ k,∀ᶠ i in u,(F i).natDegree< k
  point : ∀ᶠ i in u,eval (a i:ℚ) (F i)=x i

def Controlled (u : Ultrafilter ℕ) (V : ℕ → ℕ) (F : ℕ → ℚ[X]) :=
  ∀ᶠ i in u,∀ j,((F i).coeff j).den≤ V i

theorem family (s : Seed l a) (h : N u x∈base l a) :
    ∃ F,Family u V a x F ∧ Controlled u V F := by
  obtain ⟨f,k⟩ := SigmaGale.represent s h (nat_mem l x)
  obtain ⟨F,e⟩ := realize f
  obtain ⟨d,v⟩ := e.1
  exact ⟨F,⟨e.small,⟨d,.of_forall v⟩,mk_eq_mk.mp ((e.evaluate a).trans k)⟩,
    e.bound s (by rw [k];exact nat_mem l x)⟩

lemma Family.mul (e : Family u V a x F) (f : Family u V a y G) :
    Family u V a (fun i => x i*y i) (fun i => F i*G i) := by
  obtain ⟨d,p⟩ := e.degree
  obtain ⟨k,q⟩ := f.degree
  refine ⟨(e.small.pair f.small).map (fun v => v.1*v.2),⟨d+k,?_⟩,?_⟩
  · filter_upwards [p,q] with i h j
    exact (natDegree_mul_le ..).trans_lt (by omega)
  filter_upwards [e.point,f.point] with i h j
  rw [eval_mul,h,j,Nat.cast_mul]

lemma Family.agree (s : Seed l a) (e : Family u V a x F) (w : Family u V a y G)
    (h : x =ᶠ[u] y) : F =ᶠ[u] G := by
  obtain ⟨d,p⟩ := e.degree
  obtain ⟨k,q⟩ := w.degree
  apply identity s e.small w.small p q
  filter_upwards [e.point,w.point,h] with i m n h
  rw [m,n,h]

#print axioms Family
#print axioms Controlled
#print axioms family
#print axioms Family.mul
#print axioms Family.agree
end
end SigmaFoam
