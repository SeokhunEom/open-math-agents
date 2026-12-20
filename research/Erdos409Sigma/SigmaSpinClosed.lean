import SigmaSpinEquations

/-! Move the singular point to the target field while preserving the input and all three weighted identities. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {F K R C : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Field C]
variable {S : Subalgebra F K} {φ : K →+* R} {ι : K →+* C}
variable {a q r t x y : K} {s : ℚ} {n i j L : ℕ}
variable {α β : ℚ} {ψ : K →+* C}
variable {U : Type} [Field U] [CharZero U] {D : U →+ U} {σ : K →+* U}
variable {w z : K}

lemma marked (f : Flow ℚ D) (agree : Agrees D σ ι ψ) (u : s≠0) (v : 1+s≠0)
    (e : D (σ a)=(-2*(1+s)) • σ a) (p : D (σ q)=σ q) (h : D (σ r)=s • σ r)
    (n : σ (source a q r)≠0) (j : ι (source a q r)≠0)
    (m : ψ (output a q r)=0) (z : ψ (second t q r)=0) (w : ψ t=(s:C)) :
    Target s (ι a) (ι q) (ι r) (ψ a) (ψ q) (ψ r) := by
  obtain ⟨_,a₁,a₂,a₃⟩ := paces u v
  have k := fixed_source f e p h
  have b := agree _ k
  rw [map_source,map_source] at b
  rw [map_output] at m
  rw [map_second,w] at z
  have i : D (σ q)=(1:ℚ) • σ q := by rwa [one_smul]
  have d : a∣source a q r := dvd_mul_right _ _
  have g : q∣source a q r :=
    dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right ..) (by decide : (2:ℕ)≠0)) _
  exact ⟨linked f agree e i a₁ d k n j,linked f agree e h a₂ d k n j,
    linked f agree i h a₃ g k n j,b,m,z⟩

theorem target (F : Type) [Field F] [Algebra F K] [Algebra.FiniteType F K] [IsAlgClosed C]
    (f : Flow ℚ D) (base : ∀ x, D (σ x)=0 → ∃ c, algebraMap F K c=x)
    (u : s≠0) (v : 1+s≠0)
    (e : D (σ a)=(-2*(1+s)) • σ a) (p : D (σ q)=σ q) (h : D (σ r)=s • σ r)
    (n : σ (source a q r)≠0) (j : ι (source a q r)≠0)
    (m : φ (output a q r)=0) (z : φ (second t q r)=0)
    (dt : D (σ t)=0) (w : ι t=(s:C)) :
    ∃ A Q T, Target s (ι a) (ι q) (ι r) A Q T := by
  obtain ⟨ψ,b,l⟩ := specialize F φ ι
  have agree : Agrees D σ ι ψ := by
    intro x dx
    obtain ⟨c,rfl⟩ := base _ dx
    exact l c
  exact ⟨_,_,_,marked f agree u v e p h n j (b _ m) (b _ z) ((agree _ dt).trans w)⟩

#print axioms marked
#print axioms target
end
end SigmaSpin
