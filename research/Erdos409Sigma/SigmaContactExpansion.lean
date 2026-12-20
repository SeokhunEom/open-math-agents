import SigmaContactResonance

/-! Removing the constant term leaves seventeen distinct pairs of weights. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {b c : Cube d}

def terms : Finset (Cube 2) := (Finset.univ.filter fun j => j.1.val≤1).erase (0,0,0)

lemma expansion (a q r : K) : ∑ b∈terms, powers a q r 2 b=output a q r := by
  let U : Finset (Cube 2) := Finset.univ.filter fun j => j.1.val≤1
  have p : ((0,0,0) : Cube 2)∈U := by simp [U]
  have t := Finset.sum_erase_add _ (powers a q r 2) p
  change ∑ b∈U.erase (0,0,0), powers a q r 2 b = _
  rw [eq_sub_iff_add_eq.mpr t]
  unfold U
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [powers,output,G]
  ring

lemma support {i : Cube 2} (h : i∈terms) :
    i.1.val≤1 ∧ 0< i.1.val+i.2.1.val+i.2.2.val := by
  obtain ⟨e,p⟩ := Finset.mem_erase.mp h
  refine ⟨(Finset.mem_filter.mp p).2,?_⟩
  by_contra t
  exact e (Prod.ext (Fin.ext (by simp only [Fin.val_zero];omega))
    (Prod.ext (Fin.ext (by simp only [Fin.val_zero];omega))
      (Fin.ext (by simp only [Fin.val_zero];omega))))

lemma unique {i j : Cube 2} (h : i∈terms) (g : j∈terms)
    (a : left i=left j) (b : right i=right j) : i=j := by
  obtain ⟨m,n⟩ := support h
  obtain ⟨p,q⟩ := support g
  unfold left at a
  unfold right at b
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

#print axioms expansion
#print axioms support
#print axioms unique
end
end SigmaContact
