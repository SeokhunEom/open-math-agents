import SigmaPadSelect

/-! A largest coordinate normalizes any nonzero row. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}


lemma major (p : ℕ) [Fact p.Prime] (h : e≠0) :
    ∃ j,e j≠0 ∧ Box p ((e j)⁻¹ • e) 1 ∧ ∀ i,padicNorm p (e i)≤ padicNorm p (e j) := by
  obtain ⟨v,d⟩ : ∃ v,e v≠0 := Function.ne_iff.mp h
  obtain ⟨j,_,g⟩ := univ.exists_max_image (fun i => padicNorm p (e i))
    ⟨v,mem_univ v⟩
  have m : e j≠0 := by
    intro a
    have b := g v (mem_univ _)
    rw [a,padicNorm.zero] at b
    exact padicNorm.nonzero d (b.antisymm (padicNorm.nonneg _))
  refine ⟨j,m,fun i => ?_,fun i => g i (mem_univ _)⟩
  rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,padicNorm.div]
  exact div_le_one_of_le₀ (g i (mem_univ _)) (padicNorm.nonneg _)

lemma reduce (h : Space V) (b : V e) (y : e≠0)
    (v : ∀ i,i∉s → e i=0) :
    ∃ j∈s,Fits p V s j (pick p V s j) := by
  obtain ⟨j,a,f,_⟩ := major p y
  have t : ∃ g,Fits p V s j g := by
    refine ⟨_,h.scale _ b,f,fun i m => ?_,?_⟩
    · rw [Pi.smul_apply,v i m,smul_zero]
    rw [Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ a]
  exact ⟨j,not_not.mp (fun m => a (v j m)),by rw [pick,dite_eq_left t];exact t.choose_spec⟩

#print axioms major
#print axioms reduce
end
end SigmaPad
