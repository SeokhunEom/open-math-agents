import SigmaCrossSizes

/-! At one of the first two positions a rigid chart meets the matching height bound. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}
open Polynomial
open SigmaRigidPaths (Seen Matches charts)
open SigmaTurning (Frame total)
variable {P : ℚ[X]} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

lemma chart_choice (w : d<e) (t : Matches N 3 Z Q A)
    (c : ∀ i≤1,Edge d e N (Q i) (A i) (Q (i+1)) (A (i+1))) :
    ∃ i≤1,SigmaCofactor.Direct (charts Z i) ∧
      A i ≤ ceiling e N (charts Z i).2.natDegree := by
  have u (i : ℕ) (b : i≤1) : A i ≤ cubic e N := (c i b).cubic w
  have s := t.2.1
  rcases s.types with ⟨g,_⟩|⟨_,f⟩
  · obtain ⟨i,b,k⟩ : ∃ i≤1,A i ≤ high e N := by
      rcases (c 0 (by decide)).choose w with h|h
      · exact ⟨0,by decide,h⟩
      exact ⟨1,by decide,h⟩
    have a := s.nonlinear i (by omega)
    have j := a.chart_degree.trans ((t.1.degrees i (by omega)).trans g)
    change total (charts Z i)=4 at j
    rcases (show SigmaTurning.Model (charts Z i) from a.model) with ⟨p,_⟩|⟨p,h⟩
    · rw [total,p,natDegree_X] at j
      have y : (charts Z i).2.natDegree=2 := by omega
      exact ⟨i,b,⟨p,.inl y⟩,by rw [y];exact k⟩
    rw [total,p,h,natDegree_X] at j
    omega
  rcases f 0 (by decide) with ⟨p,h⟩|⟨p,h⟩
  · exact ⟨0,by decide,⟨p,.inr h⟩,by rw [h];exact u _ (by decide)⟩
  exact ⟨0+1,by decide,⟨p,.inr h⟩,by rw [h];exact u _ (by decide)⟩

#print axioms chart_choice
end
end SigmaCross
