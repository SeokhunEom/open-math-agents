import SigmaSpinHighest

/-! A rational logarithmic flow cannot preserve a kernel annihilating the critical product. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q T : Prop} {s c a : ℚ} {n m k : ℕ} {i j : Cube 2}
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module ℚ V]
variable {u : K →ₗ[ℚ] V} {D : Derivation ℚ K K} {x y z : K}

lemma visible {ι : Type} (f : ι → V) {S : Finset ι} {i : ι}
    (h : i∈S) (e : ∑ j∈S,f j=0) :
    f i∈Submodule.span ℚ (f '' (↑S \ {i})) := by
  have t := Finset.sum_erase_add _ f h
  rw [e,add_comm] at t
  rw [eq_neg_of_add_eq_zero_left t]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨a,b⟩ := Finset.mem_erase.mp hj
  exact Submodule.subset_span ⟨j,⟨b,a⟩,rfl⟩

lemma trivial_rate (e : Ratio D.toLinearMap.toAddMonoidHom c) : c=0 := by
  obtain ⟨b,p,h⟩ := e
  change D (algebraMap ℚ K b)=_ at h
  rw [D.map_algebraMap] at h
  exact (mul_eq_zero.mp ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp h.symm)).resolve_right p

lemma unstable (f : Flow ℚ D.toLinearMap.toAddMonoidHom)
    (e : D x=(-2*(1+s)) • x) (p : D y=y) (h : D z=s • z)
    (m : u (output x y z)=0) (g : ∀ w, u w=0 → u (D w)=0)
    (s₀ : s≠0) (s₁ : 1+s≠0) (r : Q ∨ T)
    (k : ∀ i : Cube 2, u (powers x y z 2 i)≠0 ↔ survives A Q T i) : False := by
  obtain ⟨c,v,j⟩ := orient r s₀ A
  apply (k _).mpr (survives_peak A Q T c s)
  have l : ∑ i∈terms,u (powers x y z 2 i)=0 := by rw [←map_sum,expansion,m]
  let j₀ := peak A Q T c s
  change u (powers x y z 2 j₀)∈(⊥ : Submodule ℚ V)
  refine project_set (B:=⊥) (β:=rate s) (g:=u) (S:=↑terms \ {j₀})
    (u:=powers x y z 2) f g (measured f e p h j₀) (measured f e p h)
    (visible (u ∘ powers x y z 2) j l) ?_
  intro i hi a₀
  rw [Submodule.mem_bot]
  by_contra b
  exact hi.2 (peak_only v s₀ s₁ hi.1 ((k i).mp b)
    (sub_eq_zero.mp (trivial_rate (D:=D) a₀)).symm)

#print axioms visible
#print axioms trivial_rate
#print axioms unstable
end
end SigmaSpin
