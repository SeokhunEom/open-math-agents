import SigmaPrimitivePivot

/-! Choose a prime relation of smallest degree in the last variable. -/

namespace SigmaPrimitive
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {R K L : Type} [CommRing R] [IsDomain R] [Field L] [Field K]
variable {φ : R[X] →+* L} {f g : R[X]}

variable [UniqueFactorizationMonoid R]

omit [IsDomain R] in
lemma piece (h : f≠0) (a : φ f=0) :
    ∃ p : R[X],Prime p ∧ p∣f ∧ φ p=0 := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (h rfl).elim
  | unit _ s => exact ((s.map φ).ne_zero a).elim
  | mul g i u r ih =>
    rw [map_mul,mul_eq_zero] at a
    rcases a with w|w
    · exact ⟨i,Irreducible.prime r,dvd_mul_right ..,w⟩
    obtain ⟨p,b,d,k⟩ := ih u w
    exact ⟨p,b,dvd_mul_of_dvd_right d _,k⟩

lemma minimum (s : ∃ f : R[X],f ≠ 0 ∧ φ f=0) :
    ∃ f : R[X],Prime f ∧ φ f=0 ∧
      ∀ g : R[X],g≠0 → φ g=0 → f.natDegree≤g.natDegree := by
  have u : ∃ n,∃ g : R[X],g≠0 ∧ φ g=0 ∧ g.natDegree=n := by
    obtain ⟨g,k,b⟩ := s
    exact ⟨_,g,k,b,rfl⟩
  obtain ⟨g,k,b,e⟩ := Nat.find_spec u
  obtain ⟨p,v,⟨w,r⟩,a⟩ := piece k b
  have m : p.natDegree≤g.natDegree := by
    rw [r,natDegree_mul v.ne_zero (right_ne_zero_of_mul (r ▸ k))]
    omega
  refine ⟨p,v,a,?_⟩
  intro t h j
  exact m.trans (e.le.trans (Nat.find_min' u ⟨t,h,j,rfl⟩))

#print axioms piece
#print axioms minimum
end
end SigmaPrimitive
