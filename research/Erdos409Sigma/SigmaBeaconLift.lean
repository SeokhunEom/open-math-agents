import SigmaBeaconTransport
import SigmaBeaconDisk

/-! Realize the selected pair over the same number field as the three original coordinates. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}
variable {K : Type} [Field K] [CharZero K] (ι ψ : K →+* ℂ)
variable {u w o m n : K}

omit [CharZero K] in
lemma choose_lifts (k : Chosen (ι u/p) (ι w/q) (ι o/r) x y) :
    ∃ m n : K, Chosen (u/p) (w/q) (o/r) m n ∧ ι m=x ∧ ι n=y := by
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨_,_,Or.inl ⟨rfl,rfl⟩,?_,?_⟩ <;> simp
  · refine ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),?_,?_⟩ <;> simp
  refine ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl⟩),?_,?_⟩ <;> simp

lemma all_inside (t : Point s p q r (ι u) (ι w) (ι o)) (h : Size s p q r)
    (k : Chosen (u/p) (w/q) (o/r) m n) (g : Same (ι m) (ι n)) : ‖ψ m‖<1 := by
  apply inside (small (transfer ι ψ t) h) _ (agrees ι ψ g)
  simpa only [map_div₀,map_natCast] using selected ψ k

#print axioms choose_lifts
#print axioms all_inside
end
end SigmaBeacon
