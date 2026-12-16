import SigmaTiltInverse

/-! Extract the homogeneous bound from the shears at all nonnegative integer slopes. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]

def inflate : Form K →+* Form K :=
  put (C.comp MvPolynomial.C) (fun b => C (MvPolynomial.X b)*X) X

lemma section_eq (s : Bool → K) (f : Form K) :
    (inflate f).map (MvPolynomial.eval (-s)) =
      (tilt (-s) f).map (MvPolynomial.eval (fun _ => 0)) := by
  have t : (mapRingHom (MvPolynomial.eval (-s))).comp inflate =
      (mapRingHom (MvPolynomial.eval (fun _ => 0))).comp (tilt (-s)) := by
    apply unique <;> simp [inflate,tilt]
  exact DFunLike.congr_fun t _

theorem grid [CharZero K] (f : Form K) {d : ℕ}
    (h : ∀ s : Bool → ℕ, (tilt (-(fun b => (s b : K))) f).natDegree ≤ d) :
    (inflate f).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  apply MvPolynomial.funext_set (fun _ => Set.range (fun k : ℕ => -(k : K)))
    (fun _ => Set.infinite_range_of_injective (by intro p q e;simpa using e))
  intro w a
  choose s hs using fun b => a b (Set.mem_univ b)
  have e : w= -(fun b => (s b : K)) := funext fun b => (hs b).symm
  rw [map_zero,e,←coeff_map,section_eq]
  exact coeff_eq_zero_of_natDegree_lt ((natDegree_map_le.trans (h s)).trans_lt hn)

#print axioms section_eq
#print axioms grid
end
end SigmaTilt
