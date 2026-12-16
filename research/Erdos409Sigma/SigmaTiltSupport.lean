import SigmaSurfaceDegreeSurface

/-! A vanishing form gives a dependence among a finite set of low-weight monomials. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]
open SigmaSurfaceDegree (Tile Index fst snd total together)
variable {m : ℕ}

abbrev Power := Option Bool →₀ ℕ

def weight (t : Power) := t none + t (some true) + t (some false)

def value (x y z : S) (t : Power) :=
  (x^t (some true) * y^t (some false)) * z^t none

lemma expand (v : K →+* S) (w : Bool → S) (z : S)
    (p : MvPolynomial (Option Bool) K) :
    put v w z (MvPolynomial.optionEquivLeft K Bool p) =
      ∑ t∈p.support,v (p.coeff t)*value (w true) (w false) z t := by
  conv_lhs => rw [p.as_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro t _
  rw [MvPolynomial.optionEquivLeft_monomial,put_term,mul_assoc]
  rfl

theorem support [Algebra K L] (w : Bool → L) (z : L) {f : Form K}
    (h : f≠0) (e : put (algebraMap K L) w z f=0) (d : (inflate f).natDegree ≤ 17) :
    ∃ T : Finset Power,(∀ t∈T,weight t ≤ 17) ∧
      ¬LinearIndependent K (fun t : T => value (w true) (w false) z t.val) := by
  let p := (MvPolynomial.optionEquivLeft K Bool).symm f
  have v : MvPolynomial.optionEquivLeft K Bool p=f := AlgEquiv.apply_symm_apply _ _
  rw [←v,expand] at e
  refine ⟨p.support,?_,?_⟩
  · intro t a
    have n := MvPolynomial.mem_support_iff.mp a
    rw [←MvPolynomial.optionEquivLeft_coeff_some_coeff_none K Bool,v] at n
    exact weights d n
  intro m
  have b : ∑ t : p.support,p.coeff t.val • value (w true) (w false) z t.val=0 := by
    simp only [Algebra.smul_def]
    exact (sum_attach p.support _).trans e
  have n : p≠0 := by
    intro y
    rw [y,map_zero] at v
    exact h v.symm
  obtain ⟨i,a⟩ := MvPolynomial.support_nonempty.mpr n
  exact MvPolynomial.mem_support_iff.mp a
    (Fintype.linearIndependent_iff.mp m _ b ⟨i,a⟩)

#print axioms expand
#print axioms support
end
end SigmaTilt
