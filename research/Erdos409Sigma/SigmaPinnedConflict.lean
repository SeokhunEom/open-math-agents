import SigmaPinnedAlign

/-! The translated polynomials would give four exact transitions and hence the negative identity. -/

namespace SigmaPinned
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame Run Record start finish total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts invLine inverse Nonlinear)
variable {N K i j h : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {f : Frame} {F G : ℚ[X]} {c : ℚ}
variable {H : ℕ → ℤ}

lemma shift (Z : ℕ → Frame) (q : ℕ → ℕ) (i : ℕ) (t : ℚ) :
    (arg Z q (i+1)).eval (1*(t-(q i:ℤ))+(q (i+1):ℤ))=(arg Z q i).eval t := by
  simp only [arg,eval_comp,eval_add,eval_sub,eval_X,eval_C,Int.cast_natCast]
  congr 1
  ring

lemma motion (m : Matches N 4 Z q a) (w : Parallel Z H) (b : i < 4) :
    SigmaAffineLift.Matches (graph Z q i) (graph Z q (i+1)) (q i) (q (i+1)) 1 := by
  intro t
  have l := congrArg (eval ((arg Z q i).eval t)) (m.1.path.step i b)
  have r := coordinate m w b (1*(t-(q i:ℤ))+(q (i+1):ℤ))
  rw [shift] at r
  simp only [start,finish,eval_add,eval_sub,eval_mul,eval_one,eval_pow,
    coordinate m w b.le t,r] at l
  rw [graph,graph,eval_comp,eval_comp,shift]
  exact l.symm

lemma excludes (m : Matches N 4 Z q a) (o : ∀ i ≤ 4,Odd (q i)) (w : Parallel Z H) :
    False := by
  have v := SigmaOffset.rigid (graph Z q) (fun i => (q i:ℤ))
    (fun _ h => graph_degree m w h) (fun i h => by exact_mod_cast o i h)
    (fun _ h => motion m w h)
  have t := value m w (by decide : 0 ≤ 4)
  rw [v,eval_neg,eval_X] at t
  have r := (m.1.run.row 0 (by decide)).primeA.pos
  have : (0:ℚ) < a 0 := by exact_mod_cast r
  linarith [Nat.cast_nonneg (α:=ℚ) (q 0)]

#print axioms shift
#print axioms motion
#print axioms excludes
end
end SigmaPinned
