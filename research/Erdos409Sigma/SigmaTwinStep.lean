import SigmaDyadicAll

/-! Polynomial equalities for two consecutive contacts, with all denominators cleared. -/

namespace SigmaTwin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S]
variable {L M U m n w x y : R}

def phi (z : R) := z^2+z+1
def D (z : R) := (phi z)^2
def slopeIn (L w : R) := -2*L*w*D w-(2*w+1)
def slopeOut (L w : R) := (L*D w-1)*(2*w+1)
def constIn (L w : R) := L*w^2*D w-w^3*(w+2)
def constOut (L w : R) := L*phi w*D w-3*w*(w+1)

structure Step (L M m w x : R) : Prop where
  lead : L = M*m^4
  linear : slopeOut L w * D x = m^3 * slopeIn M x * D w
  const : constOut L w * D x = m^2 * constIn M x * D w

lemma Step.map (h : Step L M m w x) (f : R →+* S) :
    Step (f L) (f M) (f m) (f w) (f x) := by
  refine ⟨by rw [h.lead,map_mul,map_pow],?_,?_⟩
  · simpa only [slopeIn,slopeOut,D,phi,map_mul,map_add,map_sub,map_neg,map_pow,map_one,
      map_ofNat] using congrArg f h.linear
  simpa only [constIn,constOut,D,phi,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat]
    using congrArg f h.const

lemma Step.eval {ι : Type} {L M m w x : ι → R} (h : ∀ i,
    Step (L i) (M i) (m i) (w i) (x i)) : Step L M m w x := by
  refine ⟨?_,?_,?_⟩
  · ext i
    exact (h i).lead
  · ext i
    exact (h i).linear
  ext i
  exact (h i).const

#print axioms Step.map
#print axioms Step.eval
end
end SigmaTwin
