import SigmaProductGrowthEventual

/-! Small nonnegative rows have a collision among bounded sums. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset
open scoped Classical
variable {m n r d B K : ℕ} {I : Type} [Fintype I]

def total (v : Fin d → ℕ) (a : Fin d → ℕ) := ∑ i,a i*v i

lemma bound {v a : Fin d → ℕ} (s : ∀ i,v i ≤ B) (k : ∀ i,a i < K) :
    total v a ≤ d*K*B := by
  calc
    _ ≤ ∑ _i : Fin d,K*B := sum_le_sum fun i _ => Nat.mul_le_mul (k i).le (s i)
    _ = _ := by simp [mul_assoc]

lemma collision (f : Fin d → I → ℕ) (h : ∀ i j, f i j ≤ B)
    (p : (d*K*B+1)^Fintype.card I < K^d) :
    ∃ a b : Fin d → ℕ, a≠b ∧ (∀ i,a i < K) ∧ (∀ i,b i < K) ∧
      ∀ j,total (fun i => f i j) a=total (fun i => f i j) b := by
  let k (x : Fin d → Fin K) i := (x i).val
  let g (x : Fin d → Fin K) (j : I) : Fin (d*K*B+1) :=
    ⟨total (fun i => f i j) (k x),Nat.lt_succ_of_le (bound (fun i => h i j) (fun i => (x i).isLt))⟩
  obtain ⟨a,b,v,w⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa only [Fintype.card_fun,Fintype.card_fin] using p)
  exact ⟨k a,k b,fun z => v (funext fun i => Fin.ext (congrFun z i)),
    fun i => (a i).isLt,fun i => (b i).isLt,fun j => congrArg Fin.val (congrFun w j)⟩

#print axioms bound
#print axioms collision
end
end SigmaPackBox
