import SigmaShiftsAll

/-! On a root-free disk, each nonconstant integral factor has large absolute value at the center. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}

def value (z : ℂ) : ℤ[X] →+* ℂ := eval₂RingHom (Int.castRingHom ℂ) z

def Safe (P : ℤ[X]) (z : ℂ) (r : ℝ) := ∀ w : ℂ,‖z-w‖≤ r → value w P≠0

lemma Safe.dvd (h : Safe P z r) (e : Q∣P) : Safe Q z r := by
  obtain ⟨T,rfl⟩ := e
  exact fun w b v => h w b (by rw [map_mul,v,zero_mul])

lemma Safe.lower (h : Safe P z r) (d : P.natDegree≠0) (u : 1≤ r) : r≤‖value z P‖ := by
  let f := Int.castRingHom ℂ
  have i : Function.Injective f := Int.cast_injective
  have b : P≠0 := fun e => d (by rw [e,natDegree_zero])
  have q := (Polynomial.map_ne_zero_iff i).mpr b
  have a : ∀ w∈(P.map f).roots,r≤‖z-w‖ := by
    intro w v
    by_contra! k
    apply h w k.le
    rw [Polynomial.mem_roots q,IsRoot,eval_map] at v
    exact v
  have e : 1≤‖(P.map f).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective i]
    change 1≤‖(P.leadingCoeff:ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr b)
  have v := IsAlgClosed.splits (P.map f)
  have g := SigmaShifts.lower _ (zero_le_one.trans u) a
  rw [←v.natDegree_eq_card_roots,natDegree_map_eq_of_injective i] at g
  change r≤‖eval₂ f z P‖
  rw [←eval_map,v.eval_eq_prod_roots,norm_mul]
  exact (le_self_pow₀ u d).trans (g.trans (le_mul_of_one_le_left (norm_nonneg _) e))

#print axioms value
#print axioms Safe
#print axioms Safe.dvd
#print axioms Safe.lower
end
end SigmaTide
