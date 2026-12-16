import SigmaTiltForm

/-! Affine shears in the two base coordinates are invertible. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]

def tilt (s : Bool → K) : Form K →+* Form K :=
  put (C.comp MvPolynomial.C)
    (fun b => C (MvPolynomial.X b)+C (MvPolynomial.C (s b))*X) X

lemma tilt_put (s : Bool → K) (v : K →+* S) (w : Bool → S) (z : S) :
    (put v w z).comp (tilt s)=put v (fun b => w b+v (s b)*z) z := by
  apply unique <;> simp [tilt]

lemma undo (s : Bool → K) (f : Form K) : tilt (-s) (tilt s f)=f := by
  have h : (tilt (-s)).comp (tilt s)=RingHom.id (Form K) := by
    apply unique <;> simp [tilt]
    constructor <;> ring
  exact DFunLike.congr_fun h _

lemma injective (s : Bool → K) : Function.Injective (tilt s) :=
  Function.LeftInverse.injective (undo s)

lemma tilt_ne_zero {f : Form K} (s : Bool → K) (h : f≠0) : tilt s f≠0 := by
  exact fun e => h (injective s (e.trans (map_zero _).symm))

#print axioms tilt_put
#print axioms undo
#print axioms injective
#print axioms tilt_ne_zero
end
end SigmaTilt
