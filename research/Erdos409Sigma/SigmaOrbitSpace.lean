import SigmaSpectrumAll

/-! The sum of all generalized eigenspaces forms a differential algebra. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

abbrev pool (D : Derivation F K K) := ⨆ p : F, part D p

lemma include_part (h : x ∈ part D p) : x ∈ pool D :=
  (le_iSup (part D) p) h

lemma closed (h : x ∈ pool D) : D x ∈ pool D := by
  refine Submodule.iSup_induction (motive := fun u => D u ∈ pool D) _ h
    (fun _ _ hx => include_part (part_map hx)) (by simp) ?_
  intro u v a b
  rw [map_add]
  exact Submodule.add_mem _ a b

variable [CharZero F]

lemma product_mem (h : x ∈ pool D) (g : y ∈ pool D) : x*y ∈ pool D := by
  refine Submodule.iSup_induction (motive := fun u => u*y ∈ pool D) _ h ?_ (by simp) ?_
  · intro i a hx
    refine Submodule.iSup_induction (motive := fun v => a*v ∈ pool D) _ g
      (fun _ _ hy => include_part (pair_mem hx hy)) (by simp) ?_
    intro u v e f
    rw [mul_add]
    exact Submodule.add_mem _ e f
  intro u v e f
  rw [add_mul]
  exact Submodule.add_mem _ e f

omit [CharZero F] in
lemma fixed (e : D x=0) : x ∈ pool D := by
  by_cases u : x=0
  · simp [u]
  exact include_part (constant 0 e u).member

def ringOf (D : Derivation F K K) : Subalgebra F K where
  carrier := ↑(pool D)
  add_mem' := (pool D).add_mem
  algebraMap_mem' := fun t => fixed (D.map_algebraMap t)
  one_mem' := fixed D.map_one_eq_zero
  mul_mem' := product_mem

lemma mem_ring : x ∈ ringOf D ↔ x ∈ pool D := Iff.rfl

omit [CharZero F] in
lemma contains [IsAlgClosed F] [FiniteDimensional F V]
    (c : ∀ z∈V,D z∈V) (hx : x ∈ V) : x ∈ pool D := by
  obtain ⟨s⟩ := packet c hx
  rw [←s.sum]
  exact Submodule.sum_mem _ fun p hp => include_part (s.spec p hp)

#print axioms include_part
#print axioms closed
#print axioms product_mem
#print axioms fixed
#print axioms mem_ring
#print axioms contains
end
end SigmaOrbit
