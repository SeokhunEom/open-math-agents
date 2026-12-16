import SigmaCorrespondenceTripleKernels

/-! A finite equation list and rational prediction list imply finite block types. -/

namespace SigmaCorrespondence
noncomputable section
open Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {R : Type} [CommRing R] {f g : R →+* L} {x y z x' y' z' : L}
variable {P : Path F} {u v : ℤ} {m n : ℕ} {G : Graph L}
open SigmaTilt (put Plane Form)
variable {B : Type} [Field B] {a q r a' q' r' : L}

theorem types {I J : Type} [Finite I] [Finite J] (k : F ≤ K)
    (w : I → Triple K) (r : J → Triple K × Triple K)
    (a : ∀ i,AlgebraicIndependent K (axesOf P i))
    (b : ∀ i,∃ j,w j ≠ 0 ∧ MvPolynomial.aeval (args P i) (w j)=0)
    (c : ∀ i,∃ j,Implements P i (r j)) : Types P := by
  choose t e using c
  let f (i : ℤ) := zeros (specialize K P i)
  have inst : Finite (Set.range f) := (few w a b).to_subtype
  intro m
  let tag (i : ℤ) : Set.range f × (Fin m → J) := (⟨f i,i,rfl⟩,fun j => t (i+j.val))
  refine ⟨_,inferInstanceAs (Finite (Set.range f × (Fin m → J))),tag,?_⟩
  intro u v h
  have d : f u=f v := congrArg (fun x => x.1.val) h
  obtain ⟨p,l⟩ := classified d
  refine ⟨_,fun _ x => p _ (k x),?_⟩
  have y : ∀ i : ℕ,i < m → Triad (bridge d) P (u+i) (v+i) := by
    intro i s
    induction i with
    | zero => simpa using l
    | succ i ih =>
      have z : t (u+i)=t (v+i) := congrArg (fun x => x.2 ⟨i,by omega⟩) h
      rw [Nat.cast_succ,←add_assoc,←add_assoc]
      exact (ih (by omega)).next p (e _) (z.symm ▸ e (v+i))
  exact fun i x => (y i x).1

#print axioms types
end
end SigmaCorrespondence
