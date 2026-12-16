import SigmaTranslatedPrimeObstruction

/-! For a monic integer polynomial with coefficients of absolute value at most one, every complex root has norm at most two. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

structure Short (P : ℤ[X]) : Prop where
  monic : P.Monic
  small : ∀ i : ℕ,|P.coeff i| ≤ 1

lemma Short.bound (v : Short P) (h : (P.map (algebraMap ℤ ℂ)).IsRoot z) :
    ‖z‖ ≤ 2 := by
  have e := v.monic.map (algebraMap ℤ ℂ)
  have b := IsRoot.norm_lt_cauchyBound e.ne_zero h
  have a : ‖z‖₊ ≤ 2 := by
    apply b.le.trans
    rw [cauchyBound,e.leadingCoeff,nnnorm_one,div_one,show (2:ℝ≥0)=1+1 from one_add_one_eq_two.symm]
    apply add_le_add_left
    refine Finset.sup_le (fun i _ => ?_)
    have t : ‖(P.coeff i:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast v.small i
    rw [coeff_map,algebraMap_int_eq]
    change ‖(P.coeff i:ℂ)‖₊ ≤ 1
    exact NNReal.coe_le_coe.mp t
  exact_mod_cast a

def Pool (d : ℕ) := {z : ℂ | (∃ f : ℚ[X],f≠0 ∧ f.natDegree ≤ d ∧ aeval z f=0) ∧
    ∃ P : ℤ[X],Short P ∧ aeval z P=0}

lemma low (e : z ∈ Pool d) :
    ∃ p : ℤ[X],p.Monic ∧ p.natDegree ≤ d ∧ aeval z p=0 ∧
      ∀ t ∈ (p.map (algebraMap ℤ ℂ)).roots,‖t‖ ≤ 2 := by
  obtain ⟨⟨f,w,h,r⟩,P,b,s⟩ := e
  have a : IsIntegral ℤ z := ⟨P,b.monic,s⟩
  have c := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ a
  refine ⟨minpoly ℤ z,minpoly.monic a,?_,minpoly.aeval ℤ z,?_⟩
  · rw [← (minpoly.monic a).natDegree_map (algebraMap ℤ ℚ),←c]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ z r) w).trans h
  have u := minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z P).trans s)
  rw [c] at u
  have m := map_dvd (Polynomial.mapRingHom (algebraMap ℚ ℂ)) u
  change ((minpoly ℤ z).map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) ∣
    (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) at m
  rw [Polynomial.map_map,Polynomial.map_map,←IsScalarTower.algebraMap_eq] at m
  intro t x
  exact b.bound (IsRoot.dvd (mem_roots'.mp x).2 m)

#print axioms Short.bound
#print axioms low
end
end SigmaRecurrence
