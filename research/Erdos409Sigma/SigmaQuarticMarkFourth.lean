import SigmaQuarticMarkSeparated
import SigmaQuarticMarkDrop

/-! A fourth power factor is impossible and the square part is squarefree up to content. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2

lemma at_zero (l : Line A T u v) (h : X^2 ∣ row A T u v) : False := by
  have g := ((dvd_pow_self _ (by decide : 2≠0))).trans h
  obtain ⟨P,e⟩ := g
  obtain ⟨Q,k⟩ := drop h
  have i := congrArg (eval (0:ℤ)) e
  have j := congrArg (eval (0:ℤ)) k
  simp [row,geo] at i
  simp [row,geo,derivative_mul] at j
  have z : u*(A+T)=0 := by linear_combination (1-T)*i+T*j
  exact (mul_pos l.den (add_pos l.top l.base)).ne' z

lemma no_fourth (l : Line A T u v) (i : Irreducible G) (p : 0< G.natDegree)
    (h : G^4 ∣ row A T u v) : False := by
  have d := (pow_dvd_pow G (by decide : 2≤4)).trans h
  have b := (parity l i p d).2
  have n : v≠0 := by rintro rfl;simp at b
  have k := i.dvd_symm prime_X.irreducible (fourth_drop i p n h)
  exact at_zero l ((pow_dvd_pow_of_dvd k 2).trans d)

lemma repeated (i : Irreducible G) (p : 0< G.natDegree) (d : G ∣ F)
    (y : G ∣ derivative F) : G^2 ∣ F := by
  obtain ⟨H,rfl⟩ := d
  rw [derivative_mul] at y
  have z := (dvd_add_left (dvd_mul_right G (derivative H))).mp y
  have k := (i.prime.dvd_or_dvd z).resolve_left (fun c =>
    p.ne' (SigmaPolyGraph.derivative_separate i p G i dvd_rfl c))
  rw [sq]
  exact mul_dvd_mul_left G k

lemma base_simple (l : Line A T u v) (e : row A T u v=D^2*B) :
    SigmaPolyGraph.Separate D (derivative D) := by
  intro G i d t
  by_contra h
  have g := repeated i (Nat.pos_of_ne_zero h) d t
  apply no_fourth l i (Nat.pos_of_ne_zero h)
  rw [e,show G^4=(G^2)^2 by ring]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd g 2) _

#print axioms at_zero
#print axioms no_fourth
#print axioms repeated
#print axioms base_simple
end
end SigmaQuarticMark
