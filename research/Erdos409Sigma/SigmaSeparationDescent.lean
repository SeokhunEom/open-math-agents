import SigmaSeparationResultant

/-! A simple common root descends to the ground field. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}

lemma descend (hx : IsAlgebraic K x) (p q : K[X]) (m : aeval x p=0) (n : aeval x q=0)
    (f : L[X]) (s : L) (a : f*(X-C x)=C s*p.map (algebraMap K L))
    (b : IsCoprime f (q.map (algebraMap K L))) : x ∈ (algebraMap K L).range := by
  let d := (minpoly K x).map (algebraMap K L)
  have v : d ∣ f*(X-C x) := by
    rw [a]
    exact dvd_mul_of_dvd_right (Polynomial.map_dvd (algebraMap K L) (minpoly.dvd K x m)) _
  have w : d ∣ q.map (algebraMap K L) :=
    Polynomial.map_dvd (algebraMap K L) (minpoly.dvd K x n)
  obtain ⟨u,t,g⟩ := b
  have j : d ∣ X-C x := by
    rw [←one_mul (X-C x),←g,add_mul,mul_assoc,mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left w _) _)
  have e := natDegree_le_of_dvd j (X_sub_C_ne_zero x)
  rw [natDegree_X_sub_C] at e
  have h : (minpoly K x).natDegree ≤ 1 := by
    simpa only [d,natDegree_map] using e
  exact minpoly.natDegree_eq_one_iff.mp (h.antisymm (minpoly.natDegree_pos hx.isIntegral))

#print axioms descend
end
end SigmaSeparation
