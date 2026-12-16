import SigmaPaintRank

/-! The multiples of a polynomial relation give a lower bound on the missing dimension. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset MvPolynomial
open scoped Classical
variable {H I : Type} [Fintype H] {d c D : ℕ}

lemma defect (x : I → H → ℕ) (p : MvPolynomial H ℚ)
    (hp : p ∈ restrictDegree H ℚ d) (hn : p ≠ 0) (h : Zeros x p) (c : ℕ) :
    ((grid (d+c) x).map (Int.castRingHom ℚ)).rank + (c+1)^Fintype.card H ≤
    (d+c+1)^Fintype.card H := by
  let A := restrictDegree H ℚ c
  let B := restrictDegree H ℚ (d+c)
  have e (q : A) : p*q.val ∈ B := by
    rw [mem_restrictDegree_iff_sup] at hp
    have t := (mem_restrictDegree_iff_sup H q.val c).mp q.property
    apply (mem_restrictDegree_iff_sup _ _ _).mpr
    intro j
    exact (degreeOf_mul_le j _ _).trans (Nat.add_le_add (hp j) (t j))
  let l : A →ₗ[ℚ] B :=
    ((LinearMap.mulLeft ℚ p).domRestrict A).codRestrict B e
  let m := sample x (d+c)
  have w (q : A) : l q ∈ LinearMap.ker m := by
    apply LinearMap.mem_ker.mpr
    ext i
    change aeval (point (x i)) (p*q.val) = 0
    rw [map_mul,h i,zero_mul]
  let v := l.codRestrict (LinearMap.ker m) w
  have g : Function.Injective v := by
    intro a b u
    have z : p*a.val = p*b.val := congrArg (fun j : LinearMap.ker m => j.val.val) u
    exact Subtype.ext (mul_left_cancel₀ hn z)
  have b := LinearMap.finrank_le_finrank_of_injective g
  rw [sample_rank,←dimension H c,←dimension H (d+c),← m.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left b _

#print axioms defect
end
end SigmaPaint
