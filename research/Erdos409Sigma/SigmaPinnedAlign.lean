import SigmaPinnedLine

/-! Use the inverse of the first base to align each chart at its actual sample. -/

namespace SigmaPinned
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame Run Record start finish total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts invLine inverse Nonlinear)
variable {N K i j h : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {f : Frame} {F G : ℚ[X]} {c : ℚ}
variable {H : ℕ → ℤ}

def arg (Z : ℕ → Frame) (q : ℕ → ℕ) (i : ℕ) : ℚ[X] :=
  (invLine (Z 0).1).comp (X-C (q i:ℚ)+C (q 0:ℚ))

def graph (Z : ℕ → Frame) (q : ℕ → ℕ) (i : ℕ) : ℚ[X] :=
  (Z i).2.comp (arg Z q i)

def Parallel (Z : ℕ → Frame) (H : ℕ → ℤ) :=
  ∀ i ≤ 4,(Z i).1=(Z 0).1+C (H i:ℚ)

variable (m : Matches N 4 Z q a) (w : Parallel Z H)
include m w

lemma graph_degree (b : i ≤ 4) : (graph Z q i).natDegree ≤ 3 := by
  have d := origin m.2.1 (w 1 (by decide))
  have t : (X-C (q i:ℚ)+C (q 0:ℚ)).natDegree ≤ 1 := by compute_degree!
  rw [graph,natDegree_comp,arg,natDegree_comp,(inverse d).2.2,one_mul]
  exact (Nat.mul_le_mul (degree (m.2.1.nonlinear i b)).2.1 t).trans (by decide)

lemma value (b : i ≤ 4) :
    (graph Z q i).eval (q i:ℚ)=(a i:ℚ) := by
  have v := (inverse (origin m.2.1 (w 1 (by decide)))).2.1
  have h := m.1.fits 0 (by decide)
  have t := congrArg (eval ((min (q 0) (a 0) : ℕ):ℚ)) v
  rw [eval_comp,h.1,eval_X] at t
  rw [graph,eval_comp,arg,eval_comp,eval_add,eval_sub,eval_X,eval_C,eval_C,sub_self,zero_add,t]
  exact (m.1.fits i b).2

lemma coordinate (b : i ≤ 4) (t : ℚ) :
    (Z i).1.eval ((arg Z q i).eval t)=t := by
  have d := origin m.2.1 (w 1 (by decide))
  have l := congrArg (eval ((min (q 0) (a 0) : ℕ):ℚ)) (w i b)
  rw [(m.1.fits i b).1,eval_add,(m.1.fits 0 (by decide)).1,eval_C] at l
  rw [w i b,eval_add,eval_C,arg,eval_comp,←eval_comp,(inverse d).1,
    eval_X,eval_add,eval_sub,eval_X,eval_C,eval_C]
  linarith only [l]

#print axioms graph_degree
#print axioms value
#print axioms coordinate
end
end SigmaPinned
