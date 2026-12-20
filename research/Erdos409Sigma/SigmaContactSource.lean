import SigmaContactFrequencies

/-! Within a pair of weights, independence reduces to the powers of the known input. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

def others (F : Type) [Field F] [Algebra F K] (z : K) (i : ℕ) :=
  Submodule.span F ((fun j : ℕ => z^j) '' (Set.univ \ {i}))

def slab (F : Type) [Field F] [Algebra F K] (a q r : K) (b : Cube d) :=
  ((others F (source a q r) b.1.val).map ((LinearMap.mul F K) (adjust q r b))).comap
    ((LinearMap.mul F K) ((q*r)^(2*d)))

lemma allow (u : left b=left c) (v : right b=right c) (h : b≠c) :
    powers a q r d c∈slab F a q r b := by
  refine ⟨source a q r ^ c.1.val,Submodule.subset_span
    ⟨_,⟨Set.mem_univ _,(different u v h).symm⟩,rfl⟩,?_⟩
  change adjust q r b*source a q r^c.1.val=(q*r)^(2*d)*powers a q r d c
  rw [mul_comm _ (powers ..),lifted,same u v,mul_comm]

lemma deny [IsDomain K] (l : LinearIndependent F (fun i : ℕ => source a q r^i))
    (u : q≠0) (v : r≠0) (b : Cube d) :
    powers a q r d b∉slab F a q r b := by
  rintro ⟨z,h,e⟩
  change adjust q r b*z=(q*r)^(2*d)*powers a q r d b at e
  rw [mul_comm _ (powers ..),lifted,mul_comm (source .. ^ _)] at e
  have m : adjust q r b≠0 := mul_ne_zero (pow_ne_zero _ u) (pow_ne_zero _ v)
  have j := mul_left_cancel₀ m e
  subst z
  exact linearIndependent_iff_notMem_span.mp l _ h

#print axioms allow
#print axioms deny
end
end SigmaContact
