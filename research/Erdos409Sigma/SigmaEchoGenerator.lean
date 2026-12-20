import SigmaContactAlternatives

/-! Transversality in a valuation ring makes a generator of the residue kernel available. -/

namespace SigmaEcho
noncomputable section
open SigmaContact Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}

lemma generator (f : Flow F D) (ch : ∀ x y : K,x∣y ∨ y∣x)
    (uv : ∀ x, φ x≠0 → IsUnit x)
    (h : φ (D t)≠0) (z : φ x=0) : t∣x := by
  rcases ch t x with u|⟨b,k⟩
  · exact u
  have m : φ b≠0 := by
    intro g
    apply h
    rw [k,f.prod,map_add,map_mul,map_mul,z,g,mul_zero,zero_mul,zero_add]
  rw [k]
  simpa only [mul_one] using mul_dvd_mul (dvd_refl x) ((uv b m).dvd : b∣(1:K)) 

lemma divide (g : ∀ x, φ x=0 → t∣x) (n : ℕ) (e : ¬t^n∣x) :
    ∃ k< n,∃ b, φ b≠0 ∧ x=b*t^k := by
  induction n generalizing x with
  | zero => exact (e (by simp)).elim
  | succ n ih =>
    by_cases h : φ x=0
    · obtain ⟨v,rfl⟩ := g _ h
      have a : ¬t^n∣v := by
        intro p
        apply e
        rw [pow_succ']
        exact mul_dvd_mul_left _ p
      obtain ⟨k,p,b,u,d⟩ := ih a
      exact ⟨k+1,by omega,b,u,by rw [d,pow_succ];ring⟩
    exact ⟨0,by omega,x,h,by simp⟩

#print axioms generator
#print axioms divide
end
end SigmaEcho
