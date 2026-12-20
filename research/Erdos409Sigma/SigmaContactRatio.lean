import SigmaContactDependence

/-! A dependence among logarithmic eigenvectors differentiates to coefficient equations. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}
variable {i' j' : ℕ} {z w : R}
variable {I V : Type} [AddCommGroup V] [Module F V] {g : K →ₗ[F] V} {u : I → K}
variable {α : F} {β c b : I → F} {B : Submodule F V}

def Ratio (D : K →+ K) (w : F) : Prop :=
  ∃ c : F, c≠0 ∧ D (algebraMap F K c) = algebraMap F K (w*c)

lemma Flow.one_term (f : Flow F D) (z : K) (h : D z=α • z) {a₀ b₀ : F}
    (p : D (algebraMap F K a₀)=algebraMap F K b₀) :
    D (a₀ • z)=(b₀+α*a₀) • z := by
  rw [Algebra.smul_def,f.prod,p,h,Algebra.smul_def,Algebra.smul_def,map_add,map_mul]
  ring

lemma equations [Fintype I] (f : Flow F D) (clean : ∀ z, g z=0 → g (D z)=0)
    (e : D x=α • x) (p : ∀ i, D (u i)=β i • u i)
    (h : LinearIndependent F (g ∘ u)) (a₀ : ∑ i, c i • g (u i)=g x)
    (r : ∀ i, D (algebraMap F K (c i))=algebraMap F K (b i)) :
    ∀ i, b i=(α-β i)*c i := by
  have w : g (∑ i, c i • u i - x)=0 := by
    rw [map_sub,map_sum]
    simp only [map_smul,a₀,sub_self]
  have l := clean _ w
  rw [map_sub,map_sum] at l
  simp only [fun i => f.one_term _ (p i) (r i),e,map_sub,map_sum,map_smul] at l
  rw [←a₀,Finset.smul_sum] at l
  simp only [smul_smul,←Finset.sum_sub_distrib,←sub_smul] at l
  intro i
  have k := Fintype.linearIndependent_iff.mp h
    (fun j => b j+β j*c j-α*c j) l i
  linear_combination k

#print axioms Flow.one_term
#print axioms equations
end
end SigmaContact
