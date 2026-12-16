import SigmaAffineConstant

/-! The first two transitions exclude linear graphs. Hence the common degree is two or three. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e : Change}
open Change
set_option exponentiation.threshold 5000
variable {t w : ℚ}
variable {A B : ℚ[X]} {l' : ℚ}
variable {D : ℚ[X]} {m n : ℚ}
variable {K i j : ℕ} {U V' : ℕ → ℤ} {L : ℕ → Change} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}
variable (h : Track K R U V' F G)
include h

lemma Track.lower (p : 2 ≤ K) : 2 ≤ (F 0).natDegree := by
  by_contra! d
  have y := h.sample 1 (by omega)
  have x := (h.sample 0 (by omega)).coef3
  have z := (h.sample 2 p).coef3
  have a := y.residue
  have b := y.coef3
  have c := y.base3
  exact no_linear (b:=V' 1) (c:=V' 2) (r:=U 1) (h.fits 0 (by omega)) (h.fits 1 (by omega)) (by omega)
    (by rw [h.degree (by omega : 1 ≤ K)];omega)
    (by rw [h.degree p];omega) (h.point (by omega)) (h.point (by omega))
    (h.point p) (by omega) (by omega) (by omega) (by omega) y.odd
    (by rw [Int.odd_iff];omega) y.three

lemma Track.double (p : 2 ≤ K) (a : i ≤ K) (t : R^600*V' i ≤ U i^3) :
    SigmaDyadic.Chain K F U V' G := by
  have d (j : ℕ) (w : j ≤ K) : (F j).natDegree=2 :=
    (h.degree w).trans (le_antisymm (h.margin a t) (h.lower p))
  intro j w
  have z := h.sample j w.le
  exact ⟨⟨d j w.le,d (j+1) w,h.point w.le,h.ne _ w,h.fits _ w⟩,
    z.odd,(h.sample (j+1) w).odd,z.residue⟩

theorem Track.either (p : 2 ≤ K) : SigmaDyadic.Chain K F U V' G ∨
    (∀ i ≤ K,(F i).natDegree=3 ∧ U i^3 < R^600*V' i) := by
  by_cases b : ∃ i ≤ K,R^600*V' i ≤ U i^3
  · obtain ⟨i,v,t⟩ := b
    exact Or.inl (h.double p v t)
  by_cases d : (F 0).natDegree=2
  · left
    intro j w
    have z := h.sample j w.le
    exact ⟨⟨(h.degree w.le).trans d,(h.degree w).trans d,h.point w.le,h.ne _ w,h.fits _ w⟩,
      z.odd,(h.sample (j+1) w).odd,z.residue⟩
  right
  intro i v
  refine ⟨?_,lt_of_not_ge (fun w => b ⟨_,v,w⟩)⟩
  have := h.lower p
  have := h.upper v
  have := h.degree v
  omega

#print axioms Track.lower
#print axioms Track.double
#print axioms Track.either
end
end SigmaAffineLift
