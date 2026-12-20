import SigmaCoding3Roots
import SigmaCoding3Images

/-! Only finitely many triples are possible at each shift after fixing three symbols. -/

namespace SigmaCoding3
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaMatch3 (Route Match Types)
open SigmaEncoding (join fixes)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}
variable [Algebra K M] {I : Type} [Fintype I] {J : ℤ → Fin 3 → B}

def advance (x : Fin 3 → M) (z : M) : Fin 3 → M :=
  ![((x 0+1)*SigmaCorrespondence.phi (x 1)-1)/(x 2)^2,x 2,z]

def levels (a : Fin 3 → M) (w : I → Quad K) : ℕ → Finset (Fin 3 → M)
  | 0 => {a}
  | n+1 => (levels a w n).biUnion fun x =>
    univ.biUnion fun i => (options x (w i)).image (advance x)

lemma follow {a : Fin 3 → M} {w : I → Quad K} (v : ℕ → Fin 3 → M)
    (e : v 0=a) (g : ∀ i,AlgebraicIndependent K (v i))
    (t : ∀ i,v (i+1)=advance (v i) (v (i+1) 2))
    (h : ∀ i,∃ j,w j≠0 ∧
      MvPolynomial.aeval ![v i 0,v i 1,v i 2,v (i+1) 2] (w j)=0) :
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
end SigmaCoding3
