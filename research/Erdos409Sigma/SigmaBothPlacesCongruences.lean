import SigmaBothPlacesAvoid

/-! Exclude congruences between the first base and the next cofactor. -/

namespace SigmaBothPlaces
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaPlace
open Polynomial
open SigmaLogarithm (tangentAt)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
variable {F : IntermediateField (constants l) (U u)} {h₀ h₁ h₂ : Polynomial F}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
variable {I : Type} [Fintype I]

def hit (d k N : ℕ) (p : Fin (d+1) → ℤ) (q b : ℕ) :=
  p≠0 ∧ (∀ i,(p i).natAbs≤N^k) ∧ (b:ℤ) ∣ ∑ i,p i*(q:ℤ)^i.val

lemma miss (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,region (N i) (A i) (R i)) (h : Broad u N (start R A 0))
    {y : ℕ → Fin (d+1) → ℤ} (b : Small u N plain y)
    (t : ∀ᶠ i in u,hit d k (N i) (y i) (R i 0) (A i 1)) : False := by
  obtain ⟨P,Q,f⟩ := window l s h
  let v := fun j : Fin (d+1) => (⟨liftQ u (fun i => (y i j:ℚ)),
    coefficient l (b.map fun p => p j) (t.mono fun _ e => e.2.1 j)⟩ : constants l)
  have e (j) : (v j : U u)=liftQ u (fun i => (y i j:ℚ)) := rfl
  apply avoid f (poly v) (live (t.mono fun _ p => p.1) e)
  rw [transfer _ e]
  exact divide_int (t.mono fun _ p => p.2.2) (prime f)

theorem residues (d k : ℕ) :
  ∃ j : ℕ,0<j ∧ ∀ᶠ n : ℕ in atTop,∀ V : Finset (Fin (d+1) → ℤ),V.card^j ≤ n →
    ∃ E : Finset (ℕ × ℕ),E.card^(j+1) ≤ n^j ∧
      ∀ a q,region n a q → (∃ p∈V,hit d k n p (q 0) (a 1)) → (q 0,a 0)∈E := by
  let K := fun n (x : ℕ × ℕ) j => ∃ a q,region n a q ∧
    hit d k n j (q 0) (a 1) ∧ (q 0,a 0)=x
  have b : saving K := by
    apply savings
    intro u N x y l d c t
    choose! A R s p e using fun i (h : K (N i) (x i) (y i)) => h
    have z : Broad u N (start R A 0) := by
      intro k E f
      filter_upwards [d k E f,t] with i g w
      exact fun v => g (by rw [←e i w];exact v)
    exact miss l (t.mono fun i w => s i w) z c (t.mono fun i w => p i w)
  obtain ⟨d,p,t⟩ := b
  refine ⟨d,p,?_⟩
  filter_upwards [t] with n t
  intro V g
  obtain ⟨E,v,e⟩ := t V g
  refine ⟨E,v,?_⟩
  rintro a q w ⟨j,m,r⟩
  exact e _ ⟨j,m,a,q,w,r,rfl⟩

#print axioms miss
#print axioms residues
end
end SigmaBothPlaces
