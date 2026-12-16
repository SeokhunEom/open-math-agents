import SigmaOrbitSpace

/-! Use maximal ideals of the algebra of finite spectral sums in the ambient field. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

structure Place (D : Derivation F K K) (P : K → Prop) : Prop where
  zero : P 0
  proper : ¬ P 1
  add : ∀ {x y}, P x → P y → P (x+y)
  sub : ∀ {x y}, P x → P y → P (x-y)
  mul : ∀ {x y}, x∈pool D → P y → P (x*y)
  prime : ∀ {x y}, x∈pool D → y∈pool D → P (x*y) → P x ∨ P y

lemma place [CharZero F] (hx : x ∈ pool D) (h : ∀ y∈pool D,x*y ≠ 1) :
    ∃ P : K → Prop, Place D P ∧ P x := by
  let R := ringOf D
  let v : R := ⟨x,hx⟩
  have n : v ∈ nonunits R := by
    intro e
    obtain ⟨z,t⟩ := e.exists_right_inv
    exact h z z.property (congrArg Subtype.val t)
  obtain ⟨I,m,e⟩ := exists_max_ideal_of_mem_nonunits n
  let P (a : K) := ∃ l : a ∈ R, (⟨a,l⟩ : R)∈I
  refine ⟨P,⟨⟨R.zero_mem,I.zero_mem⟩,?_,?_,?_,?_,?_⟩,⟨hx,e⟩⟩
  · rintro ⟨_,o⟩
    exact (I.ne_top_iff_one.mp m.ne_top) o
  · rintro a b ⟨i,j⟩ ⟨k,l⟩
    exact ⟨R.add_mem i k,I.add_mem j l⟩
  · rintro a b ⟨i,j⟩ ⟨k,l⟩
    exact ⟨R.sub_mem i k,I.sub_mem j l⟩
  · rintro a b i ⟨k,l⟩
    exact ⟨R.mul_mem i k,I.mul_mem_left ⟨a,i⟩ l⟩
  · rintro a b i j ⟨_,u⟩
    have z : (⟨a,i⟩ : R)*⟨b,j⟩∈I := u
    exact (m.isPrime.mem_or_mem z).imp (fun h => ⟨i,h⟩) (fun h => ⟨j,h⟩)

#print axioms place
end
end SigmaOrbit
