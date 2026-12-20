import SigmaContactClamp

/-! Degrees at most 72 in each variable suffice when the order is at most 216. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

theorem dependence [CharZero F] [CharZero R] (f : Flow F D) (hs : 1+s≠0)
    (e : D a=(-2*(1+s)) • a) (p : D q=q) (h : D r=s • r)
    (m : φ (output a q r)=0) (l : φ (D (output a q r))=0)
    (o : ShortOrder φ t 217 (box F a q r 72)) (v : φ t=0) (w : φ (D t)≠0) :
    ¬LinearIndependent F (powers a q r 72) := by
  intro i
  have y := f.clamp hs e p h m l o v w
  rw [box_dim i] at y
  exact (by decide : ¬(72+1)^3 ≤ 217 * (8 * (3*72+1))) y

lemma Flow.square 
    (f : Flow F D) (b : K) (r₀ : output a q r=b*t^2) (v : φ t=0) :
    φ (output a q r)=0 ∧ φ (D (output a q r))=0 := by
  rw [r₀,pow_two,f.prod,f.prod t t]
  simp [v]

#print axioms dependence
#print axioms Flow.square
end
end SigmaContact
