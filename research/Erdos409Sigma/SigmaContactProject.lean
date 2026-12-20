import SigmaContactRatio

/-! A spanning relation only uses vectors whose weights differ by a logarithmic derivative. -/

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

lemma project [Finite I] (f : Flow F D) (clean : ∀ z, g z=0 → g (D z)=0)
    (e : D x=α • x) (p : ∀ i, D (u i)=β i • u i)
    (l : g x∈Submodule.span F (Set.range (g ∘ u)))
    (h : ∀ i, Ratio D (α-β i) → g (u i)∈B) : g x∈B := by
  obtain ⟨J,m,j,w,a₀⟩ := exists_linearIndependent' F (g ∘ u)
  have : Finite J := Finite.of_injective m j
  let := Fintype.ofFinite J
  rw [←w] at l
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp l
  choose b hb using fun i => f.scalar (c i)
  have k := equations (g:=g) (u:=u ∘ m) (β:=β ∘ m) (c:=c)
    f clean e (fun i => p (m i)) a₀ hc hb
  rw [←hc]
  apply Submodule.sum_mem
  intro i _
  by_cases r : c i=0
  · rw [r,zero_smul]; exact B.zero_mem
  exact B.smul_mem _ (h _ ⟨c i,r,(hb i).trans (congrArg (algebraMap F K) (k i))⟩)

lemma project_set [Finite I] (f : Flow F D) (clean : ∀ z, g z=0 → g (D z)=0)
    (e : D x=α • x) (p : ∀ i, D (u i)=β i • u i)
    {S : Set I} (l : g x∈Submodule.span F ((g ∘ u) '' S))
    (h : ∀ i∈S, Ratio D (α-β i) → g (u i)∈B) : g x∈B := by
  apply project (u:=fun i : S => u i.val) (β:=fun i => β i.val)
    f clean e (fun i => p i.val) _ (fun i => h _ i.property)
  refine Submodule.span_mono ?_ l
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨⟨i,hi⟩,rfl⟩

#print axioms project
#print axioms project_set
end
end SigmaContact
