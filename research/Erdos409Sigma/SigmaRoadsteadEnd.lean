import SigmaBreakwaterAll
import SigmaRoadsteadClean

/-! Excluding independence in the limiting motion in either orientation
suffices to exclude returns below a strict seventh power. -/

namespace SigmaRoadstead
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical
open SigmaDune (base)
open SigmaBracketBound (baseField)
open SigmaPoplar (axis axis_le axis_lower axis_mem)
open SigmaSycamore (pair)
open SigmaVojta.Orbit (Chain)
open SigmaBreakwater (Bank)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M V a q r : ℕ → ℕ} {l : Tendsto M u atTop}

lemma free (h : ∀ᶠ i in u,M i≤ q i) (b : N u V∉base l q) :
    AlgebraicIndependent (baseField l) (pair (N u V) (N u q)) := by
  let F := baseField l
  let E := axis l q
  let _ : Algebra F E := (inclusion (axis_lower l q)).toRingHom.toAlgebra
  have : IsScalarTower F E (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have x₀ : AlgebraicIndependent F (fun _ : Unit => N u q) :=
    algebraicIndependent_unique_type_iff.mpr fun e => SigmaHaven.outside l h (mem_acl.mpr e)
  have y₀ : AlgebraicIndependent E (fun _ : Unit => N u V) :=
    algebraicIndependent_unique_type_iff.mpr fun e => b (axis_le l q (mem_acl.mpr e))
  obtain ⟨P,d⟩ := derivation_of_independent x₀ (fun _ => (1 : U u))
  obtain ⟨D,k⟩ := derivation_of_independent y₀ (fun _ => (1 : U u))
  let Q := D.restrictScalars F
  have c : Q (N u q)=0 := D.map_algebraMap ⟨_,axis_mem l q⟩
  have j : Q (N u V)=1 := k ()
  have f : P (N u q)=1 := d ()
  apply algebraicIndependent_iff_deriv.mpr
  intro v
  refine ⟨v false • P+(v true-v false*P (N u V)) • Q,?_⟩
  intro i
  cases i <;> simp [pair,Derivation.smul_apply,smul_eq_mul,c,j,f]

theorem independent (t : Clean l V a q r) :
    AlgebraicIndependent (baseField l) (pair (N u V) (N u q)) ∨
      AlgebraicIndependent (baseField l) (pair (N u V) (N u r)) :=
  t.outside.imp (free (t.pq.mono fun _ j => j.1)) (free (t.pr.mono fun _ j => j.1))

theorem impossible
    (h : ∀ {u : Ultrafilter ℕ} {M V a q r y : ℕ → ℕ} {l : Tendsto M u atTop},
      Bank l a q r y → (∀ᶠ i in u,(a i).Prime) → Clean l V a q r →
      ¬AlgebraicIndependent (baseField l) (pair (N u V) (N u q))) :
    ∀ {x : ℕ → ℕ} {d : ℕ},Chain x → 0< d → SigmaMarsh.Returns x d → False := by
  intro x d s p w
  obtain ⟨u,V,H,K,P,b,c⟩ := sample s p w
  obtain ⟨v,M,π,m,a,q,r,y,B,L,e,j,z,g⟩ := SigmaBreakwater.line b p c
  have t := clean b e (L:=L) z p g
  have pa : ∀ᶠ i in v,(a i).Prime := z.split.mono fun _ k => k.1.pa
  exact (independent t).elim (h j pa t) (h j.flip pa t.flip)

#print axioms free
#print axioms independent
#print axioms impossible

end
end SigmaRoadstead
