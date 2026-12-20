import SigmaContactMultiplicity

/-! Monomials in the three coordinates span a differential space even for a varying slope. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}

abbrev Cube (d : ℕ) := Fin (d+1) × Fin (d+1) × Fin (d+1)

def powers (a q r : K) (d : ℕ) (b : Cube d) := a^b.1.val*q^b.2.1.val*r^b.2.2.val

def box (F : Type) [Field F] [Algebra F K] (a q r : K) (d : ℕ) :=
  Submodule.span F (Set.range (powers a q r d))

instance : FiniteDimensional F (box F a q r d) := by
  unfold box
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

lemma box_dim (h : LinearIndependent F (powers a q r d)) :
    finrank F (box F a q r d) = (d+1)^3 := by
  rw [box,finrank_span_eq_card h]
  simp only [Cube,Fintype.card_prod,Fintype.card_fin]
  ring

lemma Flow.combine (f : Flow F D) {c b : F} (p : D x=c • x) (h : D y=b • y) :
    D (x*y) = (c+b) • (x*y) := by
  rw [f.prod,p,h,add_smul,smul_mul_assoc,mul_smul_comm]

lemma Flow.stable (f : Flow F D) {c b : F}
    (e : D a=c • a) (p : D q=b • q) (h : D r=s • r)
    (g : x∈box F a q r d) : D x∈box F a q r d := by
  induction g using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    unfold powers
    rw [f.combine (f.combine (f.weight _ _ e _) (f.weight _ _ p _)) (f.weight _ _ h _)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ px py => rw [map_add]; exact Submodule.add_mem _ px py
  | smul k x hx ih =>
    obtain ⟨l,hl⟩ := f.smul k
    rw [hl]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ hx)

#print axioms box_dim
#print axioms Flow.combine
#print axioms Flow.stable
end
end SigmaContact
