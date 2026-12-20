import SigmaPadPivot

/-! Control every integral row using finitely many integral probes. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}


lemma check_all (h : Space V) (r : 0< c) (m : ∀ t i,padicNorm p (form (pick p V t i) w)< c) :
    ∀ e,V e → Box p e 1 → (∀ i,i∉s → e i=0) → padicNorm p (form e w)< c := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro e b x v
    by_cases t : e=0
    · simpa only [t,form,Pi.zero_apply,zero_mul,sum_const_zero,padicNorm.zero] using r
    obtain ⟨j,y,g⟩ := reduce (p:=p) h b t v
    let f := pick p V s j
    have z : ∀ i,i∉s.erase j → (e-e j • f) i=0 := by
      intro i n
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      by_cases a : i=j
      · rw [a,show f j=1 from g.2.2.2,mul_one,sub_self]
      have d : i∉s := fun u => n (mem_erase.mpr ⟨a,u⟩)
      rw [v i d,show f i=0 from g.2.2.1 i d,mul_zero,sub_self]
    have a := ih _ (erase_ssubset y) _ (h.sub b (h.scale (e j) g.1))
      (x.sub (scale g.2.1 (x j))) z
    have q : padicNorm p (form (e j • f) w)< c := by
      rw [smul,padicNorm.mul]
      exact (mul_le_of_le_one_left (padicNorm.nonneg _) (x j)).trans_lt (m s j)
    rw [←sub_add_cancel e (e j • f),form_add]
    exact padicNorm.nonarchimedean.trans_lt (max_lt a q)

#print axioms check_all
end
end SigmaPad
