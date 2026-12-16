import SigmaOrbitAction

/-! A lowest weight in the cofactor space determines a terminating transverse direction. -/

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
variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

lemma transverse (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4))
    (z : b-s • a∈lower (L.act a) o 0) (n : b ≠ s • a) (i : s≠0) : False := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have l := d.low _ m
  have v := V.sub_mem k (V.smul_mem s m)
  have w : L.act a b≠0 := by
    intro t
    have j := constant o (show L.act a (b-s • a)=0 by
      rw [map_sub,Derivation.map_smul,L.self,t,smul_zero,sub_zero]) (sub_ne_zero.mpr n)
    exact lt_irrefl 0 (by simpa using j.lt z)
  obtain ⟨p,g,y,j,r,h,f⟩ := lowest l v z (sub_ne_zero.mpr n)
  have np : p≠0 := fun a => by rw [a,map_zero] at h; exact lt_irrefl _ h
  have t : L.act g (b-s • a)=0 := by
    apply f.vanish l (d.low _ y _ v)
    simpa only [zero_add] using descend (commute r) z
  have e' := norm_value (norm_ne r np j) t
  have h₁ : normOp L a g (normOp L a g b)=0 := by rw [e',Derivation.map_algebraMap]
  have h₂ : L.act a (normOp L a g b)=0 := by rw [e',Derivation.map_algebraMap]
  have h₃ : normOp L a g b ≠ 0 := by
    rw [e']
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr i
  obtain ⟨n₁,u₁⟩ := norm_stop d m y r h j u
  obtain ⟨n₂,u₂⟩ := norm_stop d m y r h j (d.high _ m _ u)
  have x' := contains (d.high _ m) u
  exact obstruction e (L.self _) w (norm_one r np j) h₁ h₂ h₃ u₁ u₂ x' (closed x')
    (contains l k) (norm_pool r)

#print axioms transverse
end
end SigmaOrbit
