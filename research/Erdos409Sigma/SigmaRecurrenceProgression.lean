import SigmaRecurrenceInterpolation
import SigmaRecurrenceExpansion

/-! The sequence on any fixed residue class past the initial d entries agrees with a rational polynomial of bounded degree. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}

lemma Box.progression (b : Box M x (tests d*m) B)
    (h : (m*B+1)^d < 2^m) (t : d ≤ k) (j : Fin d) :
    ∃ f : ℚ[X],f.natDegree ≤ d ∧ ∀ n : ℕ,f.eval (n:ℚ)=((M^(k+period d*n)) x) j := by
  let V := M^period d
  let y := (M^k) x
  let u (i : ℕ) := (((V-1)^i) y) j
  refine ⟨_,expand_degree d u,fun n => ?_⟩
  have z (i : ℕ) (g : d ≤ i) : u i=0 := by
    unfold u y V
    rw [tail_zero (b.kill h) t g]
    rfl
  rw [truncate u z,add_comm k,pow_add,pow_mul,Module.End.mul_apply]
  exact (expansion V y n j).symm

#print axioms Box.progression
end
end SigmaRecurrence
