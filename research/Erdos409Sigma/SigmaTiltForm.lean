import SigmaPrimitivePrincipal

/-! A plane with an extra coordinate, and substitutions in the three variables. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]

abbrev Plane (K : Type) [Field K] := MvPolynomial Bool K
abbrev Form (K : Type) [Field K] := Polynomial (Plane K)

def put (v : K →+* S) (w : Bool → S) (z : S) : Form K →+* S :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom v w) z

@[simp] lemma put_C (v : K →+* S) (w : Bool → S) (z : S) (p : Plane K) :
    put v w z (C p)=MvPolynomial.eval₂Hom v w p := by simp [put]

@[simp] lemma put_X (v : K →+* S) (w : Bool → S) (z : S) :
    put v w z X=z := by simp [put]

@[simp] lemma put_C_C (v : K →+* S) (w : Bool → S) (z : S) (x : K) :
    put v w z (C (MvPolynomial.C x))=v x := by simp

@[simp] lemma put_C_X (v : K →+* S) (w : Bool → S) (z : S) (b : Bool) :
    put v w z (C (MvPolynomial.X b))=w b := by simp

lemma unique {f g : Form K →+* S}
    (v : ∀ a : K,f (C (MvPolynomial.C a))=g (C (MvPolynomial.C a)))
    (w : ∀ b : Bool,f (C (MvPolynomial.X b))=g (C (MvPolynomial.X b))) (z : f X=g X) :
    f=g := by
  refine Polynomial.ringHom_ext ?_ z
  have h : f.comp C = g.comp C := MvPolynomial.ringHom_ext v w
  exact fun p => DFunLike.congr_fun h p

#print axioms put_C
#print axioms put_X
#print axioms put_C_C
#print axioms put_C_X
#print axioms unique
end
end SigmaTilt
