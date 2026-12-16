import SigmaCorrespondenceScale
import SigmaCorrespondenceStep
import SigmaCorrespondenceDiscrepancy

/-! The discrepancy at the previous prime is divisible by the next prime in every common chart. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}

lemma residual (s : Step c z x w) (h : Step (c/t^2) (t*z) y (v*w))
    (p : t≠0) (n : w≠0) :
    ((1+(t^2-1)*phi z)*phi (t*z)-t^2*phi z)/w =
      w*(t^2*y*v^2*phi z-x*phi (t*z)) := by
  unfold Step at s h
  field_simp at h
  rw [div_eq_iff n]
  linear_combination (phi (t*z))*s - (phi z)*h

def Separates (F : Subfield L) (R : Subring L) (z w : L) :=
  ∀ P : F[X],P≠0 → aeval z P/w ∉ R

lemma Separates.unique {R : Subring L} (a : Separates F R z w)
    (s : Step c z x w) (h : Step (c/t^2) (t*z) y (v*w))
    (p : t≠0) (n : w≠0) (m : t ∈ F) (i : t ∈ R) (j : v ∈ R)
    (b : x ∈ R) (d : y ∈ R) (e : z ∈ R) (f : w ∈ R) : t=1 := by
  by_contra ht
  have k (u : L) (h : u ∈ R) : phi u ∈ R :=
    R.add_mem (R.add_mem (R.pow_mem h 2) h) R.one_mem
  apply a (discrepancy (⟨t,m⟩ : F))
    (discrepancy_ne (fun h => p (congrArg Subtype.val h)) (fun h => ht (congrArg Subtype.val h)))
  rw [discrepancy_eval,residual s h p n]
  exact R.mul_mem f (R.sub_mem (R.mul_mem (R.mul_mem (R.mul_mem (R.pow_mem i 2) d)
    (R.pow_mem j 2)) (k _ e)) (R.mul_mem b (k _ (R.mul_mem i e))))

#print axioms residual
#print axioms Separates.unique
end
end SigmaCorrespondence
