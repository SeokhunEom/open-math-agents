import SigmaQuarticMarkCount

/-! Large prime reductions of the first polynomial are nonzero and retain full degree for small nonzero slope. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2
open Finset
variable {Y N q : ℕ} {K : Type} [Field K]

lemma cast_large (c : 0< v.natAbs) (w : v.natAbs< q) : (v:ZMod q)≠0 := by
  intro e
  have h := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  exact w.not_ge (Nat.le_of_dvd c h)

lemma row_survives (l : Line A T u v) (w : u.natAbs ≤ N) : good N (row A T u v) := by
  intro q p n h
  let _ : Fact q.Prime := ⟨p⟩
  let f := Int.castRingHom (ZMod q)
  change (row A T u v).map f=0 at h
  have g : (geo.map f).natDegree=4 := by
    simp only [geo,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one]
    compute_degree!
  rw [row,Polynomial.map_sub,sub_eq_zero,Polynomial.map_mul,map_C] at h
  have d : f u ≠ 0 := cast_large (Int.natAbs_pos.mpr l.den.ne') (w.trans_lt n)
  have b : geo.map f ∣ C (f u) := by rw [←h];exact dvd_mul_left _ _
  have e := natDegree_le_of_dvd b (C_ne_zero.mpr d)
  rw [g,natDegree_C] at e
  omega

lemma row_large (c : 0< v.natAbs) (a : v.natAbs< q) (p : q.Prime) (A T u : ℤ) :
    ((row A T u v).map (Int.castRingHom (ZMod q))).natDegree=5 := by
  let _ : Fact q.Prime := ⟨p⟩
  let f := Int.castRingHom (ZMod q)
  have b : f v≠0 := cast_large c a
  have g : (geo.map f).natDegree=4 := by
    simp only [geo,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one]
    compute_degree!
  have t : ((C u*(C A+1)+C v*(X-C T)).map f).natDegree=1 := by
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_add,map_C,map_C,
      Polynomial.map_one,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,map_C,
      ←C.map_one,←C.map_add,←C.map_mul,add_comm,natDegree_add_C,natDegree_C_mul b,
      natDegree_sub_C,natDegree_X]
  change ((row A T u v).map f).natDegree=5
  rw [row,Polynomial.map_sub,map_C,natDegree_sub_C,Polynomial.map_mul,
    natDegree_mul (by intro h;rw [h,natDegree_zero] at t;omega)
      (by intro h;rw [h,natDegree_zero] at g;omega),t,g]

#print axioms cast_large
#print axioms row_survives
#print axioms row_large
end
end SigmaQuarticMark
