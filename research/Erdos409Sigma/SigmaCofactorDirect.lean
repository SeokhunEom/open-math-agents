import SigmaCofactorTriple

/-! One of the first two normalized rows is a quadratic or cubic cofactor graph. -/

namespace SigmaCofactor
noncomputable section
open scoped Classical
open Filter Finset Polynomial
open SigmaTurning (Frame Run Record Scale total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts Nonlinear OnAny Three)
open SigmaAtlas (Bidegree Residues)
open SigmaSieve (Chain)
variable {N B i j k n : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {P : ℚ[X]} {L : Finset (ℕ → Frame)} {D : Finset (Polynomial (ℤ[X]))}

def Direct (f : Frame) :=
  f.1=X ∧ (f.2.natDegree=2 ∨ f.2.natDegree=3)

lemma direct (m : Matches N 3 Z q a) : ∃ j≤1,Direct (charts Z j) := by
  have s := m.2.1
  rcases s.types with ⟨d,_⟩|⟨_,p⟩
  · refine ⟨0,by decide,?_⟩
    have v := s.nonlinear 0 (by decide)
    rcases v.model with g|⟨g,h⟩
    · exact g
    have b := v.chart_degree.trans d
    rw [total,g,h,natDegree_X] at b
    omega
  rcases p 0 (by decide) with ⟨w,g⟩|⟨w,g⟩
  · exact ⟨0,by decide,w,Or.inr g⟩
  exact ⟨1,by decide,w,Or.inr g⟩

lemma evaluate (m : Matches N 3 Z q a) (p : j≤1) (d : Direct (charts Z j)) :
    (charts Z j).2.eval (q j:ℚ)=(a j:ℚ) := by
  have h := p.trans (by decide : 1≤3)
  have r := (m.2.1.nonlinear j h).record (m.1.fits j h)
  have u := r.1
  rw [show (SigmaRigidPaths.chart (Z j)).1=X from d.1,eval_X] at u
  change (charts Z j).2.eval _=_
  rw [←u]
  exact r.2

#print axioms direct
#print axioms evaluate
end
end SigmaCofactor
