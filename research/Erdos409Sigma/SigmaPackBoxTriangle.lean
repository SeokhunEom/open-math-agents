import SigmaPackBoxDiagonal

/-! Bound the length of a triangular sequence of new violations by counting on the generators. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset
open scoped Classical
variable {m n r d B K : ℕ} {I : Type} [Fintype I]

lemma triangle (s : I → Fin d → ℚ) (x : Fin d → Fin d → ℚ)
    (e : ∀ j i,small B (s j i)) (p : ∀ j i,i < j → small B (x j i))
    (w : ∀ j,¬controlled B K (x j j)) (h : d ≤ K)
    (k : (d*K*B+1)^Fintype.card I < K^d)
    (l : ∀ j a b,(∀ t,linear (s t) a=linear (s t) b) → linear (x j) a=linear (x j) b) :
    False := by
  choose v f g using e
  obtain ⟨a,b,n,m,r,u⟩ := collision (fun i j => v j i) (fun i j => f j i) k
  let S := univ.filter fun i => a i≠b i
  have b₀ : S.Nonempty := by
    obtain ⟨j,t⟩ := Function.ne_iff.mp n
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  let j := S.max' b₀
  apply w j
  apply diagonal h m r (p j) _ (mem_filter.mp (max'_mem S b₀)).2
  · apply l
    intro t
    rw [funext (g t),linear_nat,linear_nat,u t]
  intro i z
  by_contra e
  exact z.not_ge (le_max' S i (mem_filter.mpr ⟨mem_univ _,e⟩))

#print axioms triangle
end
end SigmaPackBox
