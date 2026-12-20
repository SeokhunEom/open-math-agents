import SigmaPackBoxSpan
import SigmaPackBoxTriangle

/-! Strictly triangular violations are impossible beyond the dimension dictated by the box. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog
open scoped Classical
open SigmaVojta SigmaTables
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I : Type} {d : ℕ} {B K : ℕ → ℕ} {x : U u}

def Low (u : Ultrafilter ℕ) (B : ℕ → ℕ) (x : U u) := ∀ᶠ i in u,small (B i) (x.rep i)
def Fit (u : Ultrafilter ℕ) (B K : ℕ → ℕ) (x : U u) :=
  ∀ᶠ i in u,controlled (B i) (K i) (x.rep i)

theorem forbid [Fintype I] (f : Fin d → U u →ₗ[constants l] U u) (s : I → U u) (v : Fin d → U u)
    (a : ∀ i, v i∈Submodule.span (constants l) (Set.range s))
    (b : ∀ j i,Low u B (f i (s j))) (c : ∀ j i,i < j → Low u B (f i (v j)))
    (e : ∀ j,¬Fit u B K (f j (v j)))
    (p : ∀ᶠ i in u,d ≤ K i ∧ (d*K i*B i+1)^Fintype.card I < K i^d) : False := by
  have w : ∀ᶠ n in u,∀ j i,small (B n) (row f (s j) n i) :=
    eventually_all.mpr fun j => eventually_all.mpr fun i => b j i
  have g : ∀ᶠ n in u,∀ j i,i < j → small (B n) (row f (v j) n i) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    by_cases t : i < j
    · exact (c j i t).mono fun _ a _ => a
    exact .of_forall fun _ h => (t h).elim
  have z : ∀ᶠ n in u,∀ j,¬controlled (B n) (K n) (row f (v j) n j) :=
    eventually_all.mpr fun j => Ultrafilter.eventually_not.mpr (e j)
  have t := eventually_all.mpr fun j => propagate f (a j)
  obtain ⟨n,h₀,r₀,s₀,k₀,w₀⟩ := (p.and (w.and (g.and (z.and t)))).exists
  exact triangle _ _ r₀ s₀ k₀ h₀.1 h₀.2 w₀

#print axioms forbid
end
end SigmaPackBox
