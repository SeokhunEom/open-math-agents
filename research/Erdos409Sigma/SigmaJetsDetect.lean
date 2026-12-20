import SigmaFreshSubsequence

/-! A family closed under differentiation separates independent coordinates. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

def Closed (K : Subfield L) := ∀ x : L, IsAlgebraic K x → x ∈ K

lemma fixed (h : Closed K) (e : ∀ D : Derivation K L L,D x=0) : x ∈ K := by
  apply h
  by_contra w
  have a : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr w
  obtain ⟨D,t⟩ := exists_derivation a (fun _ => (1:L))
  exact zero_ne_one ((e D).symm.trans (t ()))

def Vanish (V : (I → L) → Prop) (a : I → L) :=
  ∀ y,V y → ∑ i,a i*y i=0

omit [CharZero L] in
lemma differentiate {V : (I → L) → Prop} {a : I → L}
    (h : Vanish V a) (D : Derivation K L L)
    (v : ∀ y,V y → V (fun i => D (y i))) :
    Vanish V (fun i => D (a i)) := by
  intro y w
  have g := congrArg D (h y w)
  simp only [map_sum,Derivation.leibniz,smul_eq_mul,sum_add_distrib,map_zero,
    h _ (v y w),zero_add] at g
  exact (sum_congr rfl fun i _ => mul_comm _ _).trans g

omit [CharZero L] in
lemma normalized {V : (I → L) → Prop} {a : I → L} (h : Vanish V a) (j : I) :
    Vanish V (fun i => (a j)⁻¹*a i) := by
  intro y w
  simp only [mul_assoc,←mul_sum,h _ w,mul_zero]

#print axioms fixed
#print axioms differentiate
#print axioms normalized
end
end SigmaJets
