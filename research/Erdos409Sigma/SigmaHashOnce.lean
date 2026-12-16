import SigmaHashRestrict

/-! One affine congruence modulo a prime preserves polynomial sparsity at the cost of a factor at most eight times that prime. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

def Cut (x : I → H → ℕ) (h : H) (B m d k : ℕ) : Prop :=
  ∃ (p : ℕ) (J : Type) (_ : Fintype J) (g : J ↪ I),
    p ∈ primes (B^m) (B^(m+1)) ∧ Fintype.card I ≤ 8*p*Fintype.card J ∧
    Sparse (x ∘ g) d k ∧ Eqn p h (x ∘ g)

theorem once (h : H) (dim : 2 ≤ Fintype.card H)
    (E m d k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    ∃ D L, ∀ᶠ n : ℕ in atTop, ∀ {I : Type} [Fintype I] (x : I → H → ℕ),
      Function.Injective x → (∀ i j,x i j ≤ (base n)^E) →
      (base n)^(m+3) ≤ Fintype.card I → Sparse x D L → Cut x h (base n) m d k := by
  let c := 8*k*Fintype.card H*d
  let T := Cube H (d+c) → F
  obtain ⟨D,L,w⟩ := find_prime H dim E m (cost T k) hm (cost_pos T hk)
  refine ⟨max (d+c) D,max 2 (2*L),?_⟩
  filter_upwards [w,base_large 2] with n l b
  intro I inst x xi u a s
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) a)
  have s0 : Sparse x (d+c) 2 :=
    pull x (Function.Embedding.refl I) (by decide : 0 < 1) s (by simp)
      (by simp) (le_max_left _ _)
  obtain ⟨J,f,g,V,m0,y⟩ := compress (d := d) (c := c) x (8*k) le_rfl s0
  have s1 := pull x g (by decide : 0 < 2) s m0 (le_max_right _ _) (le_max_right _ _)
  have a1 : (base n)^(m+2) ≤ Fintype.card J := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    refine (Nat.mul_le_mul_right _ b).trans ?_
    rw [mul_comm,←pow_succ]
    exact a.trans m0
  obtain ⟨p,e,t⟩ := l (x ∘ g) (xi.comp g.injective) (fun i => u (g i)) a1 s1
  have : Fact p.Prime := ⟨(mem.mp e).1⟩
  obtain ⟨w,S,z,v,b0⟩ := slice (x ∘ g) h hk V y _ t (light _ _ _)
  let j : S ↪ I := (Function.Embedding.subtype _).trans g
  refine ⟨p,S,inferInstance,j,e,?_,v,equation (x ∘ j) h w (fun i => b0 _ i.property)⟩
  rw [Fintype.card_coe]
  linarith

#print axioms once
end
end SigmaSieveHash
