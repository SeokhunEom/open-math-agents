import SigmaDriverUnit
import SigmaDriverExtend

/-! A single mark modulo three turns each realized prefix into a counted path. -/

namespace SigmaDriver
noncomputable section
open Filter Finset SigmaProbes SigmaMinor SigmaIndex
open SigmaTree
open SigmaForecast (Duo readAt)
open SigmaPad (Guard)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]
variable {W : (Cube I → ℚ) → Prop} {o x y : I → ℚ} {A Q : ℕ → ℕ} {e f : Duo I}
variable {p : ℕ} [Fact p.Prime]

lemma Run.mark (r : Run M W o x A Q D n)
    (g : Guard 3 W x o M.seed.1 M.seed.2 M.mark) (w : 3≤ M.low) (j : ℕ) (t : j< n) :
    Mark M.mark (D j) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have a := r.close g w j t
  have y : 3∣(Q j+1) := by
    have z := (r.big _ t).2.2.2.2
    omega
  have b := (padicNorm.nat_lt_one_iff _ (p:=3)).mpr y
  rw [Nat.cast_add,Nat.cast_one,←(r.read _ t).2] at b
  let c := form (D j).2 x
  let d := form (D j).2 M.mark
  have u : padicNorm 3 (-(c-d))<1 := by rw [padicNorm.neg];exact a
  change padicNorm 3 (d+1)<1
  rw [show d+1=(c+1)+ -(c-d) by ring]
  exact padicNorm.nonarchimedean.trans_lt (max_lt b u)

theorem Run.path (r : Run M W o x A Q D n)
    (g : Guard 3 W x o M.seed.1 M.seed.2 M.mark) (w : 3≤ M.low)
    (a : Bounded M.box x) (h : Rich M.box (SigmaTree.keep D n)) :
    Path M D n := by
  refine ⟨h,?_,r.mark g w,r.ask⟩
  intro j t
  obtain ⟨b,c,d,e,_⟩ := r.big _ t
  exact ⟨x,a,trunc D t.le x r.keep,A j,Q j,b,c,d,e,r.read _ t⟩

#print axioms Run.mark
#print axioms Run.path
end
end SigmaDriver
