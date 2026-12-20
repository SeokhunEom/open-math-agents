import SigmaBeaconSelect

/-! Every conjugate puts one of the two selected ratios in the disk, so their common positive power puts both there. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}
variable {K : Type} [Field K] (ι ψ : K →+* ℂ)
variable {u w o m n : K}

lemma inside (b : Small a c z) (k : Chosen a c z x y) (h : Same x y) : ‖x‖<1 := by
  have e : ‖x‖<1 ∨ ‖y‖<1 := by
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Small at b <;> tauto
  rcases e with e|e
  · exact e
  obtain ⟨i,j,_,l,f⟩ := h
  have g := pow_lt_one₀ (norm_nonneg _) e l.ne'
  rw [←norm_pow,←f,norm_pow] at g
  exact lt_of_not_ge fun a => g.not_ge (one_le_pow₀ a)

lemma selected {α β γ : K} (k : Chosen α β γ m n) : Chosen (ι α) (ι β) (ι γ) (ι m) (ι n) := by
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Chosen]

lemma agrees (h : Same (ι m) (ι n)) : Same (ψ m) (ψ n) := by
  obtain ⟨i,j,l,r,e⟩ := h
  have a : m^i=n^j := ι.injective (by rwa [map_pow,map_pow])
  exact ⟨i,j,l,r,by rw [←map_pow,←map_pow,a]⟩

#print axioms inside
#print axioms selected
#print axioms agrees
end
end SigmaBeacon
