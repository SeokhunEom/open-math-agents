import SigmaDriverRun

/-! At any fixed small prime all the realized rows read as units on the guard. -/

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

lemma primeNorm (v : a.Prime) (s : p< a) : padicNorm p a=1 :=
  (padicNorm.nat_eq_one_iff _).mpr fun t =>
    s.ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) v).mp t)

lemma Run.close (r : Run M W o x A Q D n)
    (g : Guard p W x o M.seed.1 M.seed.2 y) (w : p≤ M.low) (j : ℕ) (t : j< n) :
    padicNorm p (form (D j).2 x-form (D j).2 y)<1 := by
  obtain ⟨T,_,a,b,h,q⟩ := g
  suffices e : T (D j).1 ∧ T (D j).2 from h _ e.2
  induction j with
  | zero => rw [r.first]; exact ⟨a,b⟩
  | succ j ih =>
    obtain ⟨s,u⟩ := ih (by omega)
    obtain ⟨v,d,e,f,_⟩ := r.big (j+1) t
    exact q _ _ _ _ s u (by rw [(r.read _ t).1];exact primeNorm v (w.trans_lt e))
      (by rw [(r.read _ t).2];exact primeNorm d (w.trans_lt f)) (r.step _ t)

lemma Run.unit (r : Run M W o x A Q D n)
    (g : Guard p W x o M.seed.1 M.seed.2 y) (w : p≤ M.low) (j : ℕ) (t : j< n) :
    padicNorm p (form (D j).2 y)=1 := by
  obtain ⟨_,q,_,s,_⟩ := r.big _ t
  have v := primeNorm q (w.trans_lt s)
  have a := r.close g w j t
  let b := form (D j).2 x
  let c := form (D j).2 y
  have f : padicNorm p b=1 := by rw [show b=Q j from (r.read _ t).2,v]
  have e : padicNorm p (-(b-c))<1 := by rw [padicNorm.neg];exact a
  change padicNorm p c=1
  rw [show c=b+ -(b-c) by ring,padicNorm.add_eq_max_of_ne (f.trans_ne e.ne'),
    f,max_eq_left e.le]

#print axioms primeNorm
#print axioms Run.close
#print axioms Run.unit
end
end SigmaDriver
