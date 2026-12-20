import SigmaContactLeading

/-! The critical relation reduces the common fourth powers to two narrow strips. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

def edge (F : Type) [Field F] [Algebra F R] (Q T : R) (n : ℕ) :=
  panel F Q T 3 n ⊔ panel F Q T n 3

lemma right_side (s : F) :
    (Q+2)*G T+algebraMap F R s*(T+2)*G Q∈panel F Q T 2 2 := by
  have h := panel_mul (plus_two (F:=F) (Q:=Q) (T:=T)) (flip (geo (F:=F) (Q:=T) (T:=Q)))
  have e := panel_mul (flip (plus_two (F:=F) (Q:=T) (T:=Q))) (geo (F:=F) (Q:=Q) (T:=T))
  rw [mul_assoc (algebraMap F R s),←Algebra.smul_def]
  exact Submodule.add_mem _ (panel_le (by decide : 1≤2) le_rfl h)
    (Submodule.smul_mem _ _ (panel_le le_rfl (by decide : 1≤2) e))

lemma corner [CharZero F] (hs : 1+s≠0)
    (h : 2*(1+algebraMap F R s)*(G Q*G T)^2 = (Q+2)*G T+algebraMap F R s*(T+2)*G Q) :
    Q^4*T^4∈edge F Q T 4 := by
  have n : (2:F)*(1+s)≠0 := mul_ne_zero (by norm_num) hs
  have z : (2*(1+s)) • (G Q*G T)^2∈panel F Q T 2 2 := by
    rw [Algebra.smul_def, map_mul, map_add, map_one, map_ofNat,h]
    exact right_side s
  have p := (panel F Q T 2 2).smul_mem ((2*(1+s))⁻¹) z
  rw [inv_smul_smul₀ n] at p
  have e := Submodule.add_mem (edge F Q T 4) joined (Submodule.mem_sup_left
    (panel_le (by decide : 2≤3) (by decide : 2≤4) p))
  rwa [sub_add_cancel] at e

#print axioms right_side
#print axioms corner
end
end SigmaContact
