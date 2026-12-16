import SigmaCorrespondenceDeterminism

/-! The possible zero sets of specializations with a common relation form a finite set. -/

namespace SigmaCorrespondence
noncomputable section
open Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {R : Type} [CommRing R] {f g : R →+* L} {x y z x' y' z' : L}
variable {P : Path F} {u v : ℤ} {m n : ℕ} {G : Graph L}

def zeros (f : R →+* L) := {x | f x = 0}

def kernels (L : Type) [Field L] (p : R[X]) : Set (Set R[X]) :=
  {s | ∃ f : R[X] →+* L,(∀ x,f (C x)=0 → x=0) ∧ f p=0 ∧ s=zeros f}

lemma finite_kernels [IsDomain R] [UniqueFactorizationMonoid R] (L : Type) [Field L]
    (p : R[X]) (a : p≠0) : (kernels L p).Finite := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x h =>
    apply (Set.finite_empty : (∅ : Set (Set R[X])).Finite).subset
    rintro s ⟨f,_,e,_⟩
    exact False.elim ((h.map f).ne_zero e)
  | h₃ b t h q ih =>
    apply ((ih h).union (Set.finite_singleton {x | t ∣ x})).subset
    rintro s ⟨f,i,e,rfl⟩
    rw [map_mul,mul_eq_zero] at e
    rcases e with e|e
    · right
      obtain ⟨w,_,z,k⟩ := SigmaPrimitive.principal i ⟨t,q.ne_zero,e⟩
      have d : t ∣ w := by
        obtain ⟨v,r⟩ := k t e
        have l := (q.irreducible.isUnit_or_isUnit r).resolve_left
          (fun y => (y.map f).ne_zero z)
        obtain ⟨u,rfl⟩ := l
        refine ⟨↑u⁻¹,?_⟩
        rw [r,mul_assoc,Units.mul_inv,mul_one]
      apply Set.mem_singleton_iff.mpr
      ext x
      exact ⟨fun m => d.trans (k x m),fun ⟨y,v⟩ => by change f x=0; rw [v,map_mul,e,zero_mul]⟩
    exact Or.inl ⟨f,i,e,rfl⟩

#print axioms finite_kernels
end
end SigmaCorrespondence
