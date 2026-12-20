import SigmaForkFlowLength
import SigmaForkFlowLeading

/-! The product of the two slopes differs from the naive product by an odd square. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

lemma slopes [CharZero F] [CharZero K] (h : D A=0) (j : D B=0)
    (u : A≠0) (v : B≠0) (nb : D b≠0) (nx : D x≠0) (nr : D r≠0)
    (e : D (b*r^2)=A*(r*y)) (e' : D (x*y^2)=B*(y*r))
    (l : b∈part D 0) (k : x∈part D 0) (p : r∈part D 0) (s : y∈part D 0)
    (ny : y≠0) :
    D (D b)=0 ∧ D (D x)=0 ∧
    ∃ d : ℕ,0<d ∧ (2*(d:K)+1)^2*D b*D x=A*B := by
  obtain ⟨i,w,l'⟩ := depth l (by intro h;rw [h,D.map_zero] at nb;contradiction)
  obtain ⟨j',z,k'⟩ := depth k (by intro h;rw [h,D.map_zero] at nx;contradiction)
  obtain ⟨m,f,p'⟩ := depth p (by intro h;rw [h,D.map_zero] at nr;contradiction)
  obtain ⟨n,g,s'⟩ := depth s ny
  obtain ⟨rfl,b',x'⟩ := lengths l' k' p' s' nb nx e h u e' j v
  refine ⟨b',x',m,positive_degree p' nr,?_⟩
  have d := at_top e h b' p' s'
  have t := at_top e' j x' s' p'
  apply mul_right_cancel₀ p'.nonzero
  linear_combination (2*(m:K)+1)*D x*d+A*t

#print axioms slopes
end
end SigmaForkFlow
