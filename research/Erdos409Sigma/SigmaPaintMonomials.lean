import SigmaPaintPalette

/-! Count the rectangular monomial basis and evaluate it on natural points. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset MvPolynomial
open scoped Classical
variable {H I : Type} [Fintype H] {d c D : ℕ}

abbrev Cube (H : Type) (d : ℕ) := H → Fin (d+1)

def powers (H : Type) [Fintype H] (d : ℕ) :
    Cube H d ≃ {s : H →₀ ℕ | ∀ i,s i ≤ d} where
  toFun t := ⟨Finsupp.equivFunOnFinite.symm (fun j => (t j).val),
    fun i => Nat.le_of_lt_succ (t i).isLt⟩
  invFun s i := ⟨s.val i,Nat.lt_succ_of_le (s.property i)⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp] lemma cube_card (H : Type) [Fintype H] (d : ℕ) :
    Fintype.card (Cube H d) = (d+1)^Fintype.card H := by
  simp [Cube]

lemma dimension (H : Type) [Fintype H] (d : ℕ) :
    finrank ℚ (restrictDegree H ℚ d) = (d+1)^Fintype.card H := by
  let B : Basis (Cube H d) ℚ (restrictDegree H ℚ d) :=
    (basisRestrictSupport ℚ _).reindex (powers H d).symm
  rw [Module.finrank_eq_card_basis B,cube_card]

def point (x : H → ℕ) : H → ℚ := fun i => x i

def entry (x : H → ℕ) (t : Cube H d) : ℕ :=
  ((powers H d t).val.prod fun i n => x i ^ n)

def grid (d : ℕ) (x : I → H → ℕ) : Matrix I (Cube H d) ℤ :=
  Matrix.of fun i t => (entry (x i) t : ℤ)

def test (x : I → H → ℕ) : MvPolynomial H ℚ →ₗ[ℚ] I → ℚ :=
  LinearMap.pi fun i => (aeval (point (x i))).toLinearMap

lemma on_monomial (x : I → H → ℕ) (t : Cube H d) :
    test x (monomial (powers H d t).val 1) =
      ((grid d x).map (Int.castRingHom ℚ)).col t := by
  ext i
  change aeval (point (x i)) (monomial (powers H d t).val (1 : ℚ)) =
    ((entry (x i) t : ℤ) : ℚ)
  simp [aeval_monomial,entry,Finsupp.prod,point]

#print axioms cube_card
#print axioms dimension
#print axioms on_monomial
end
end SigmaPaint
