import SigmaAffineTable

/-! A nonzero polynomial relation with two cubics and a scalar, all having bounded coefficients. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}

structure Pencil (R : ℤ) (T V W : ℤ[X]) (x : ℤ) (f g : Fin 4 → ℤ) : Prop where
  hx : Size R 512 x
  hf : ∀ i,Size R 512 (f i)
  hg : ∀ i,Size R 512 (g i)
  rel : T*cubic f+C x*W=V*cubic g
  ne : x=0 → cubic f=0 → cubic g=0 → False

lemma col_inj {a b : Fin 4 → Digit R 512} (h : cubic (col a - col b)=0) : a=b := by
  have z : cubic (col a - col b) = cubic 0 := h.trans (by simp [cubic])
  have e := sub_eq_zero.mp (cubic_injective z)
  funext i
  have k := congrFun e i
  unfold col at k
  exact Fin.ext (by exact_mod_cast k)

theorem Table.pencil (h : Table R T V W) :
    ∃ x : ℤ,∃ f g : Fin 4 → ℤ,Pencil R T V W x f g := by
  obtain ⟨⟨k,b,c⟩,⟨l,u,v⟩,n,o⟩ := h.collision
  refine ⟨_,col b-col u,col c-col v,digit_diff h.big k l,
    fun i => digit_diff h.big (b i) (u i),fun i => digit_diff h.big (c i) (v i),?_,?_⟩
  · rw [cubic_sub,cubic_sub,map_sub]
    dsimp only [out] at o
    linear_combination o
  intro z y t
  have e : k=l := Fin.ext (by exact_mod_cast sub_eq_zero.mp z)
  exact n (by rw [e,col_inj y,col_inj t])

#print axioms col_inj
#print axioms Table.pencil
end
end SigmaAffineLift
