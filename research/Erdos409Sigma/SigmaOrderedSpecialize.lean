import SigmaOrderedPolynomial

/-! Specialization to any one row of a polynomial array has bounded degree, independently of the other entries. -/

namespace SigmaProduct
noncomputable section
open Finset MvPolynomial
open scoped Classical
variable {I H J : Type}

lemma limit (I : Type) (P : MvPolynomial (J) ℚ) :
    ∃ D, ∀ w : J → MvPolynomial I ℚ, (∀ i, (w i).totalDegree≤1) →
      (aeval w P).totalDegree≤ D := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun w _ => ?_⟩
    rw [aeval_C]
    exact (totalDegree_C c).le
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e,fun w h => ?_⟩
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le_max (hd w h) (he w h))
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1,fun w h => ?_⟩
    rw [map_mul,aeval_X]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hd w h) (h i))



def oneRow (p : I × H → ℚ) (i : I) (j : I × H) : MvPolynomial H ℚ :=
  if j.1 = i then X j.2 else C (p j)

lemma oneRow_degree (p : I × H → ℚ) (i : I) (j : I × H) : (oneRow p i j).totalDegree ≤ 1 := by
  unfold oneRow
  split <;> simp

def changeRow (p : I × H → ℚ) (i : I) (b : H → ℚ) (j : I × H) : ℚ :=
  if j.1 = i then b j.2 else p j

lemma eval_row (P : MvPolynomial (I × H) ℚ) (p : I × H → ℚ) (i : I) (b : H → ℚ) :
    eval b (aeval (oneRow p i) P) = eval (changeRow p i b) P := by
  have e : (fun j => aeval b (oneRow p i j)) = changeRow p i b := by
    funext j
    unfold oneRow changeRow
    split <;> simp
  have v := DFunLike.congr_fun (comp_aeval (oneRow p i) (aeval b)) P
  rw [e,AlgHom.comp_apply,aeval_eq_eval,aeval_eq_eval] at v
  exact v

lemma restore (p : I × H → ℚ) (i : I) :
    changeRow p i (fun j => p (i,j)) = p := by
  funext ⟨l,r⟩
  by_cases t : l = i <;> simp [changeRow,t]

#print axioms limit
#print axioms oneRow_degree
#print axioms eval_row
#print axioms restore
end
end SigmaProduct
