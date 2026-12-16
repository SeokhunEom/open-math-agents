import SigmaPivotsIntegral
import SigmaOffsetLarge

/-! If the base polynomials are translates, the common degree has to be one. -/

namespace SigmaPinned
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame Run Record start finish total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts invLine inverse Nonlinear)
variable {N K i j h : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {f : Frame} {F G : ℚ[X]} {c : ℚ}

lemma degree (l : Nonlinear f) : f.1.natDegree ≤ 2 ∧ f.2.natDegree ≤ 3 ∧ 0 < f.1.natDegree := by
  unfold Nonlinear at l
  omega

lemma line (r : Rigid 4 Z) : (Z 0).1.natDegree=1 ∨ (Z 1).1.natDegree=1 := by
  have p (i : ℕ) (t : i ≤ 4) (h : Cubic (charts Z i)) : (Z i).1.natDegree=1 := by
    have e := congrArg natDegree h.1
    simp only [charts,SigmaRigidPaths.chart,natDegree_comp,
      (inverse (r.nonlinear i t).axis_degree).2.2,mul_one,natDegree_X] at e
    exact e
  rcases r.types with ⟨a,_⟩|⟨_,b⟩
  · have v := r.nonlinear 0 (by decide)
    unfold Nonlinear at v
    unfold total at a
    omega
  exact (b 0 (by decide)).imp (p 0 (by decide)) (p 1 (by decide))

lemma origin (r : Rigid 4 Z) (h : (Z 1).1=(Z 0).1+C c) :
    (Z 0).1.natDegree=1 := by
  rcases line r with t|t
  · exact t
  have a := (degree (r.nonlinear 0 (by decide))).2.2
  rwa [h,natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C];exact a)] at t

#print axioms degree
#print axioms line
#print axioms origin
end
end SigmaPinned
