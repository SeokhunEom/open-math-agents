import SigmaHashOnce

/-! Lift two compatible affine congruences to one with bounded coefficients and the same distinguished derivative. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

lemma recast {a b : ℕ} {c d : H → ℕ} (x : H → ℕ)
    (t : a ≡ b [MOD p]) (u : ∀ j, c j ≡ d j [MOD p])
    (h : p ∣ b + ∑ j, d j * x j) : p ∣ a + ∑ j,c j * x j := by
  rw [←ZMod.natCast_eq_zero_iff] at h ⊢
  have e (j) : (c j:ZMod p) = d j := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (u j)
  have f := (ZMod.natCast_eq_natCast_iff _ _ _).mpr t
  simpa only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,f,e] using h

omit [Fintype I] in
lemma merge {x : I → H → ℕ} {h : H} {Q : ℕ} (l : Eqn Q h x) (r : Eqn p h x)
    (c : Q.Coprime p) : Eqn (Q*p) h x := by
  obtain ⟨a,u,ha,hu,hq,w⟩ := l
  obtain ⟨b,v,hb,hv,hp,z⟩ := r
  have j := hq h
  have k := hp h
  rw [hu] at j
  rw [hv] at k
  have t (s m) := Nat.chineseRemainder_lt_mul c s m (by omega) (by omega)
  refine ⟨(Nat.chineseRemainder c a b).val,
    fun i => (Nat.chineseRemainder c (u i) (v i)).val,t _ _,?_,fun _ => t _ _,?_⟩
  · have e := Nat.chineseRemainder_modEq_unique c
      (a := u h) (b := v h) (z := 1) (by rw [hu]) (by rw [hv])
    have g := Nat.mul_lt_mul_of_lt_of_lt j k
    rw [one_mul] at g
    unfold Nat.ModEq at e
    rw [Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt (t _ _)] at e
    exact e.symm
  intro i
  exact c.mul_dvd_of_dvd_of_dvd
    (recast _ (Nat.chineseRemainder c a b).property.1
      (fun j => (Nat.chineseRemainder c (u j) (v j)).property.1) (w i))
    (recast _ (Nat.chineseRemainder c a b).property.2
      (fun j => (Nat.chineseRemainder c (u j) (v j)).property.2) (z i))

#print axioms recast
#print axioms merge
end
end SigmaSieveHash
