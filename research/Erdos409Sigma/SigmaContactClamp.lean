import SigmaContactEliminate

/-! Scale the residue map by the common denominator and count the surviving dimensions. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

theorem Flow.scaled [CharZero R] [FiniteDimensional F W] [FiniteDimensional F U]
    (f : Flow F D) (st : ∀ ⦃x⦄, x∈W → D x∈W)
    (g : z≠0) (inc : ∀ ⦃x⦄, x∈W → z*φ x∈U) (e : ShortOrder φ t n W)
    (m : φ t=0) (p : φ (D t)≠0) :
    finrank F W ≤ n * finrank F U := by
  have h : Test W U D (fun x => z*φ x) :=
    ⟨st,f.smul,inc,fun _ _ _ _ => by rw [map_add,mul_add],
      fun _ _ _ => by rw [map_smul,mul_smul_comm]⟩
  apply h.bound
  intro x hx w
  by_contra r
  obtain ⟨k,b,u,a,v⟩ := e _ hx r
  rw [v] at w
  exact mul_ne_zero g (f.detect m p a k) (w k b)

theorem Flow.clamp [CharZero F] [CharZero R] (f : Flow F D) (hs : 1+s≠0)
    (e : D a=(-2*(1+s)) • a) (p : D q=q) (h : D r=s • r)
    (m : φ (output a q r)=0) (l : φ (D (output a q r))=0)
    (o : ShortOrder φ t n (box F a q r d)) (v : φ t=0) (w : φ (D t)≠0) :
    finrank F (box F a q r d) ≤ n*(8*(3*d+1)) := by
  have u := corner hs (critical f e p h m l)
  have g := right_ne_zero_of_mul_eq_one (after m)
  have st : ∀ ⦃x⦄, x∈box F a q r d → D x∈box F a q r d :=
    fun _ k => f.stable e (show D q=(1:F) • q by rwa [one_smul]) h k
  have b := f.scaled (φ:=φ) (U:=edge F (φ q) (φ r) (3*d)) st (pow_ne_zero d g)
    (fun _ a => strips u _ (clear m a)) o v w
  exact b.trans (Nat.mul_le_mul_left n edge_dim)

#print axioms Flow.scaled
#print axioms Flow.clamp
end
end SigmaContact
