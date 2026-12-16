import SigmaEncodingRoots

/-! Finite sets of pairs in the common overfield by iterating a finite choice of surfaces. -/

namespace SigmaEncoding
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaExtended (Route Match Types)
open SigmaCorrespondence (Triple asForm asForm_ne put_form)
open SigmaTilt (put)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}
variable [Algebra K M] {I : Type} [Fintype I] {J : ℤ → Bool → B}

def advance (x : Bool → M) (z : M) : Bool → M :=
  fun i => if i then ((x true+1)*SigmaCorrespondence.phi (x false)-1)/z^2 else z

def levels (a : Bool → M) (w : I → Triple K) : ℕ → Finset (Bool → M)
  | 0 => {a}
  | n+1 => (levels a w n).biUnion fun x =>
    univ.biUnion fun i => (options x (w i)).image (advance x)

lemma follow {a : Bool → M} {w : I → Triple K} (v : ℕ → Bool → M)
    (e : v 0=a) (g : ∀ i,AlgebraicIndependent K (v i))
    (t : ∀ i,v (i+1)=advance (v i) (v (i+1) false))
    (h : ∀ i,∃ j,w j≠0 ∧
      MvPolynomial.aeval ![v i true,v i false,v (i+1) false] (w j)=0) :
    ∀ n,v n∈levels a w n := by
  intro n
  induction n with
  | zero => simp only [levels,e,mem_singleton]
  | succ n ih =>
    obtain ⟨j,k,b⟩ := h n
    exact mem_biUnion.mpr ⟨_,ih,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_image.mpr ⟨_,listed (g n) k b,(t n).symm⟩⟩⟩

#print axioms follow
end
end SigmaEncoding
