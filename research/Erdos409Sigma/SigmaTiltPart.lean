import SigmaTiltWeights

/-! A triangular array gives the bivariate coefficient of a layer. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]
open SigmaSurfaceDegree (Tile Index fst snd total together)
variable {m : ℕ}

def exps (s : Tile m) : Bool →₀ ℕ := Finsupp.equivFunOnFinite.symm
  (fun b => if b then fst s else snd s)

@[simp] lemma left (s : Tile m) : exps s true=fst s := rfl
@[simp] lemma right (s : Tile m) : exps s false=snd s := rfl

lemma distinct : Function.Injective (exps (m:=m)) := by
  intro p q h
  exact together (DFunLike.congr_fun h true) (DFunLike.congr_fun h false)

def part (c : Index m → K) (j : Fin 18) : Plane K :=
  ∑ s : Tile m,MvPolynomial.monomial (exps s) (c (j,s))

lemma read_part (c : Index m → K) (j : Fin 18) (s : Tile m) :
    (part c j).coeff (exps s)=c (j,s) := by
  change MvPolynomial.coeffAddMonoidHom (exps s) (part c j)=_
  rw [part,map_sum,sum_eq_single s]
  · simp
  · intro t _ e
    simp [distinct.ne e]
  · simp

#print axioms left
#print axioms right
#print axioms distinct
#print axioms read_part
end
end SigmaTilt
