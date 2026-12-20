import SigmaForkFlowTranslate
import SigmaForkFlowThird

/-! An output whose weights are strictly on one side must be an eigenvector. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}

variable [CharZero F] [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

theorem one_side (d : Action L V W) (k : q∈V) (i : r∈V)
    (j : b∈W) (h : a∈W) (u : s≠0)
    (e : b*r^2+1=a*((s • q)^2+s • q+1))
    (nr : r≠0) (v : r∈lower (L.act q) o 0) :
    r*L.act q (L.act q r)=(L.act q r)^2 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have eq := d.low _ k
  obtain ⟨p,g,y,z,pair,neg,f⟩ := lowest eq i v nr
  have n : p≠0 := fun e => by rw [e,map_zero] at neg; exact lt_irrefl _ neg
  have er : normOp L q g r=0 := by
    have h₀ : L.act g r=0 := by
      apply f.vanish eq (d.low _ y _ i)
      simpa only [zero_add] using descend (commute pair) v
    rw [normOp,Derivation.smul_apply,h₀,smul_zero]
  obtain ⟨m,ma⟩ := norm_stop d k y pair neg z h
  obtain ⟨n',nb⟩ := norm_stop d k y pair neg z j
  obtain ⟨ρ,t,root,dt,ee,tr⟩ := shift_parameter (L.self q) (norm_one pair n z) u
  have tv := translate e root er ee ma nb tr
  have ri := contains eq i
  have ev := eval_pool (norm_pool pair) (contains (d.high _ k) j) (fixed dt) nb
  obtain ⟨w,t'⟩ := eigen ri (product_mem (Submodule.neg_mem _ ev) ri)
    (show r*(-value (normOp L q g) t b*r)=1 by linear_combination -tv)
  exact quadratic t'

#print axioms one_side
end
end SigmaForkFlow
