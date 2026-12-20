import SigmaPolyGraphAll

/-! Eliminate the slope at any double factor of a fourth-power output on an affine line. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2

def geo : ℤ[X] := X^4+X^3+X^2+X+1

def row (A T u v : ℤ) : ℤ[X] :=
  (C u*(C A+1)+C v*(X-C T))*geo-C u

def pin (A T : ℤ) : ℤ[X] :=
  (C A+1)*geo^2-geo+(C T-X)*derivative geo

def red : ℤ[X] →+* (ZMod 2)[X] := mapRingHom (Int.castRingHom (ZMod 2))

@[simp] lemma red_C (u : ℤ) : red (C u)=C (u:Z₂) := by
  change (C u).map _=_
  rw [map_C]
  rfl

@[simp] lemma red_X : red X=X := map_X _

@[simp] lemma red_deriv (F : ℤ[X]) : red (derivative F) = derivative (red F) :=
  (derivative_map F _).symm

lemma zerotwo : (2 : (ZMod 2)[X])=0 := by
  simpa only [map_ofNat,map_zero] using congrArg (C : Z₂ →+* (ZMod 2)[X]) (by decide : (2:Z₂)=0)

lemma pos {G : ℤ[X]} (h : 0 < G.natDegree) : G≠0 := by
  rintro rfl
  simp at h

lemma drop (d : G^2 ∣ F) : G ∣ derivative F := by
  obtain ⟨P,rfl⟩ := d
  rw [derivative_mul,derivative_pow]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2-1≠0)) _) _) _
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _

lemma pin_factor (h : Irreducible G) (p : 0< G.natDegree)
    (a : u≠0) (d : G^2 ∣ row A T u v) : G ∣ pin A T := by
  have b := (dvd_pow_self G (by decide : 2≠0)).trans d
  have k : G ∣ C u * pin A T := by
    have e : C u * pin A T =
        row A T u v*geo-(X-C T)*(derivative (row A T u v)*geo
          -row A T u v*derivative geo) := by
      unfold row pin
      rw [map_sub,derivative_mul,map_add,derivative_C,derivative_mul,derivative_C,
        map_add,derivative_C,derivative_one,derivative_mul,derivative_C,
        map_sub,derivative_X,derivative_C]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left b _) (dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_left (drop d) _) (dvd_mul_of_dvd_left b _)) _)
  apply (h.prime.dvd_or_dvd k).resolve_left
  intro m
  have := natDegree_le_of_dvd m (C_ne_zero.mpr a)
  rw [natDegree_C] at this
  omega

#print axioms red_C
#print axioms red_X
#print axioms red_deriv
#print axioms zerotwo
#print axioms pos
#print axioms drop
#print axioms pin_factor
end
end SigmaQuarticMark
