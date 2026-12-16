import SigmaOrbitDescent

/-! Two nested spaces for a Poisson bracket and a normalized lowering operator. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeight (stable)
variable {L : SigmaWeight.Bracket F K}

structure Action (L : SigmaWeight.Bracket F K) (V W : Submodule F K) : Prop where
  low : stable L V
  inc : V ≤ W
  high : ∀ x∈V,∀ y∈W,L.act x y∈W

omit [CharZero F] in
lemma commute (e : L.act a g=p • g) (z : K) :
    L.act a (L.act g z)=L.act g (L.act a z)+p • L.act g z := by
  rw [L.jac,e,L.skew (p • g),Derivation.map_smul,L.skew z g]
  simp [add_comm]

omit [CharZero F] in
lemma norm_ne (v : L.act a g=p • g) (i : p≠0) (j : g≠0) : L.act g a≠0 := by
  rw [L.skew,v]
  exact neg_ne_zero.mpr (smul_ne_zero i j)

lemma norm_fixed (v : L.act a g=p • g) : L.act g ((L.act g a)⁻¹)=0 := by
  apply inv_fixed
  rw [L.skew g a,v,map_neg,Derivation.map_smul,L.self,smul_zero,neg_zero]

abbrev normOp (L : SigmaWeight.Bracket F K) (a g : K) : Derivation F K K :=
  (L.act g a)⁻¹ • L.act g

lemma norm_pool (v : L.act a g=p • g) : ∀ y∈pool (L.act a),normOp L a g y∈pool (L.act a) := by
  intro y h
  have m := commute v a
  rw [L.self,Derivation.map_zero,zero_add] at m
  exact product_mem (eigen_mem (inv_eigen m)) (stable_operator (commute v) y h)

omit [CharZero F] in
lemma norm_one (v : L.act a g=p • g) (i : p≠0) (j : g≠0) : normOp L a g a=1 :=
  inv_mul_cancel₀ (norm_ne v i j)

omit [CharZero F] in
lemma norm_value (i : L.act g a≠0) (z : L.act g (b-s • a)=0) :
    normOp L a g b = algebraMap F K s := by
  rw [map_sub,Derivation.map_smul,sub_eq_zero,Algebra.smul_def] at z
  rw [normOp,Derivation.smul_apply,smul_eq_mul,z,mul_left_comm,inv_mul_cancel₀ i,mul_one]

lemma norm_stop [IsAlgClosed F] [FiniteDimensional F W] (d : Action L V W) (m : a∈V)
    (w : g∈V) (v : L.act a g=p • g) (i : o p < 0) (j : g≠0) (u : x∈W) :
    ∃ n : ℕ,(normOp L a g)^[n] x=0 := by
  have z : g∈lower (L.act a) o 0 :=
    lower_mem (show Depth (L.act a) p g 0 g from
      ⟨by simp,by rw [apply_shift,v,sub_self],j⟩).mem i
  obtain ⟨_,_,_,_,_,_,f⟩ := lowest (d.high _ m) (d.inc w) z j
  obtain ⟨n,t⟩ := stop (d.high _ m) (d.high _ w) u f i (commute v)
  exact ⟨n,by rw [normOp,SigmaWeight.iterate_scaled _ _ (norm_fixed v),t,mul_zero]⟩

#print axioms commute
#print axioms norm_ne
#print axioms norm_fixed
#print axioms norm_pool
#print axioms norm_one
#print axioms norm_value
#print axioms norm_stop
end
end SigmaOrbit
