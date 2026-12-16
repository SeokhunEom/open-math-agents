import SigmaOrbitSample
import SigmaOrbitNonsquare

/-! Taylor substitutions inside a spectral algebra and operators that translate weights. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {E : Derivation F K K} {c : K}

omit [CharZero F] in
lemma iter_pool (h : ∀ v∈pool D,E v∈pool D) (e : x∈pool D) (n : ℕ) :
    E^[n] x ∈ pool D := by
  induction n with
  | zero => exact e
  | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih

lemma eval_pool (h : ∀ v∈pool D,E v∈pool D) (e : x∈pool D) (k : v∈pool D)
    (u : E^[n] x=0) : value E v x∈pool D := by
  rw [eval_at v u]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [term,div_eq_mul_inv]
  exact product_mem (product_mem (show v^i∈ringOf D from (ringOf D).pow_mem k _)
    (iter_pool h e _)) (eigen_mem (inv_eigen
      (show D (i.factorial:K)=(0:F) • (i.factorial:K) by rw [D.map_natCast,zero_smul])))

omit [CharZero F] in
lemma stable_operator (t : ∀ x,D (E x)=E (D x)+s • E x) :
    ∀ y∈pool D,E y ∈pool D := by
  intro y hy
  refine Submodule.iSup_induction (motive := fun u => E u ∈ pool D) _ hy ?_ (by simp) ?_
  · intro p w hw
    have move (n : ℕ) : (shift D (p+s)^n) (E w)=E ((shift D p^n) w) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',Module.End.mul_apply,ih,apply_shift,t,
          pow_succ' (shift D p),Module.End.mul_apply,apply_shift,map_sub,E.map_smul,add_smul]
        abel
    obtain ⟨n,b⟩ := (mem_maxGenEigenspace _ _ _).mp hw
    apply include_part (p:=p+s)
    apply (mem_maxGenEigenspace _ _ _).mpr
    exact ⟨n,(move n).trans ((congrArg E b).trans E.map_zero)⟩
  intro u v e f
  rw [map_add]
  exact Submodule.add_mem _ e f

#print axioms iter_pool
#print axioms eval_pool
#print axioms stable_operator
end
end SigmaOrbit
