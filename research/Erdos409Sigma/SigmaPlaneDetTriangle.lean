import SigmaPlaneDetCompare

/-! Bound the total deficit below a line of constant degree by counting successive diagonals. -/

namespace SigmaPlaneDet
noncomputable section
open Filter Finset Matrix MvPolynomial
open scoped Classical
open SigmaLinear (Param)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n k p t d : ℕ}

omit [DecidableEq ι] in
lemma diagonal {e : ι → Exponent} (h : Function.Injective e) (n : ℕ) :
    (univ.filter (fun i => order (e i)=n)).card ≤ n+1 := by
  rw [←card_range (n+1)]
  apply card_le_card_of_injOn (fun i => e i 0)
  · intro i t
    have g := (mem_filter.mp t).2
    simp only [mem_coe,mem_range]
    unfold order at g
    omega
  intro i s j t g
  apply h
  have x := (mem_filter.mp s).2
  have y := (mem_filter.mp t).2
  unfold order at x y
  ext k
  fin_cases k
  · exact g
  change e i 1=e j 1
  change e i 0=e j 0 at g
  omega

omit [DecidableEq ι] in
lemma triangle {e : ι → Exponent} (h : Function.Injective e) (n : ℕ) :
    2*(univ.filter (fun i => order (e i) < n)).card ≤ n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t : univ.filter (fun i => order (e i) < n+1) ⊆
        univ.filter (fun i => order (e i) < n) ∪ univ.filter (fun i => order (e i)=n) := by
      intro i
      simp only [mem_filter,mem_univ,true_and,mem_union]
      omega
    apply (Nat.mul_le_mul_left 2 ((card_le_card t).trans (card_union_le ..))).trans
    rw [mul_add]
    apply (Nat.add_le_add ih (Nat.mul_le_mul_left 2 (diagonal h n))).trans_eq
    ring

omit [DecidableEq ι] in
lemma deficit {e : ι → Exponent} (h : Function.Injective e) (n : ℕ) :
    6*(∑ i,(n-order (e i))) ≤ n*(n+1)*(n+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b (i) : n+1-order (e i)=(n-order (e i)) + if order (e i) < n+1 then 1 else 0 := by
      split <;> omega
    simp_rw [b]
    rw [sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,mul_add]
    have d := Nat.mul_le_mul_left 3 (triangle h (n+1))
    rw [←mul_assoc] at d
    apply (Nat.add_le_add ih d).trans_eq
    ring

#print axioms diagonal
#print axioms triangle
#print axioms deficit
end
end SigmaPlaneDet
