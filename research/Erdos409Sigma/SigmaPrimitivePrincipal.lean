import SigmaPrimitiveMinimum

/-! The prime of smallest degree divides every relation over the coefficient ring. -/

namespace SigmaPrimitive
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {R K L : Type} [CommRing R] [IsDomain R] [Field L] [Field K]
variable {φ : R[X] →+* L} {f g : R[X]}

theorem principal [UniqueFactorizationMonoid R] (u : ∀ x,φ (C x)=0 → x=0)
    (s : ∃ f : R[X],f ≠ 0 ∧ φ f=0) :
    ∃ f : R[X],f≠0 ∧ φ f=0 ∧ ∀ g : R[X],φ g=0 → f∣g := by
  obtain ⟨f,k,e,h⟩ := minimum s
  have v : ¬f∣C f.leadingCoeff := by
    intro a
    apply leadingCoeff_ne_zero.mpr k.ne_zero
    exact u _ ((map_dvd φ a).elim fun t b => by rw [b,e,zero_mul])
  refine ⟨f,k.ne_zero,e,?_⟩
  intro g
  induction g using WellFounded.induction (measure (fun p : R[X] => p.natDegree)).wf with
  | h g ih =>
    intro b
    by_cases r : g=0
    · rw [r];exact dvd_zero _
    have m : f∣pivot f g := by
      by_cases a : pivot f g=0
      · rw [a];exact dvd_zero _
      exact ih (pivot f g) (drop k.ne_zero r (h g r b) a) (evaluate_pivot e b)
    have p := dvd_add m
      (dvd_mul_of_dvd_left (dvd_mul_left f (C g.leadingCoeff)) (X^(g.natDegree-f.natDegree)))
    rw [pivot,sub_add_cancel] at p
    exact (k.dvd_or_dvd p).resolve_left v

#print axioms principal
end
end SigmaPrimitive
