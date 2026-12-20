import SigmaEchoGenerator

/-! An order bound on the monomial space suffices without assuming a discrete valuation. -/

namespace SigmaEcho
noncomputable section
open SigmaContact Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}

theorem force [CharZero F] [CharZero R] [IsDomain K]
    (f : Flow F D) (ch : ∀ x y : K,x∣y ∨ y∣x) (uv : ∀ x,φ x≠0 → IsUnit x)
    (hs : 1+s≠0) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) (u : q≠0) (w : r≠0)
    (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (m : φ (output a q r)=0) (z : φ (D (output a q r))=0)
    (b : φ q≠0 ∨ φ r≠0)
    (o : ∀ x∈box F a q r 72,x≠0 → ∀ t,φ t=0 → ¬t^217∣x) :
    Resonance D s 216 := by
  by_cases j : ∀ x,φ x=0 → φ (D x)=0
  · exact (fixed_root f e p h m j b).mono (by decide)
  push Not at j
  obtain ⟨t,g,v⟩ := j
  have i (x) (hx : φ x=0) := generator f ch uv v hx
  refine alternatives f hs e p h u w l m z i g b ?_
  exact fun x hx n => divide i _ (o x hx n t g)

#print axioms force
end
end SigmaEcho
