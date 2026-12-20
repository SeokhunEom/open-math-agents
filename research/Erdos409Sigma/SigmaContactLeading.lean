import SigmaContactDegrees

/-! Subtract the unique term of bidegree four in each variable. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}

lemma flip (h : z∈panel F Q T i j) : z∈panel F T Q j i := by
  apply (show panel F Q T i j ≤ panel F T Q j i from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨a,e,b,g,rfl⟩
  rw [mul_comm]
  exact tile g e

lemma along (e : k≤ i) : Q^k∈panel F Q T i j := by
  simpa using (tile (F:=F) (Q:=Q) (T:=T) e (Nat.zero_le j))

lemma first : Q∈panel F Q T 1 0 := by
  simpa using (along (F:=F) (Q:=Q) (T:=T) (j:=0) le_rfl : Q^1∈panel F Q T 1 0)

lemma plus_two : Q+2∈panel F Q T 1 0 := by
  rw [←one_add_one_eq_two]
  exact Submodule.add_mem _ first (Submodule.add_mem _ panel_one panel_one)

lemma geo : G Q∈panel F Q T 2 0 :=
  Submodule.add_mem _ (Submodule.add_mem _ (along le_rfl)
    (panel_le (by decide : 1≤2) le_rfl first)) panel_one

lemma low : G Q^2 - Q^4∈panel F Q T 3 0 := by
  have t : G Q^2 - Q^4 = (2:F) • (Q^3)+(3:F) • (Q^2)+(2:F) • Q+1 := by
    simp only [G,Algebra.smul_def,map_ofNat]
    ring
  rw [t]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (along le_rfl)) (Submodule.smul_mem _ _ (along (by decide))))
    (Submodule.smul_mem _ _ (panel_le (by decide : 1≤3) le_rfl first))) panel_one

lemma geo_prod : G Q*G T∈panel F Q T 2 2 := by
  have h := panel_mul (geo (F:=F) (Q:=Q) (T:=T)) (flip (geo (F:=F) (Q:=T) (T:=Q)))
  exact h

lemma joined : Q^4*T^4-(G Q*G T)^2∈panel F Q T 3 4 ⊔ panel F Q T 4 3 := by
  have e : Q^4*T^4-(G Q*G T)^2 = -((G Q^2-Q^4)*G T^2)-Q^4*(G T^2-T^4) := by ring
  rw [e]
  refine Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.mem_sup_left ?_))
    (Submodule.mem_sup_right ?_)
  · have h := panel_mul (low (F:=F) (Q:=Q) (T:=T))
      (panel_pow (flip (geo (F:=F) (Q:=T) (T:=Q))) 2)
    exact h
  have h := panel_mul (along (F:=F) (Q:=Q) (T:=T) (i:=4) (j:=0) le_rfl)
    (flip (low (F:=F) (Q:=T) (T:=Q)))
  exact h

#print axioms flip
#print axioms along
#print axioms first
#print axioms plus_two
#print axioms geo
#print axioms low
#print axioms geo_prod
#print axioms joined
end
end SigmaContact
