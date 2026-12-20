import SigmaPinChoice

/-! Identify the formal coefficient rows, keeping a pointwise bound on both parts of the rational scaling. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}
open SigmaPackBox (Low Fit width)
open SigmaTri (field)
open SigmaQuint (Window origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}
open SigmaTri (val source)
open SigmaQuint (pick next Captures zero)
variable {I : Type} {Z : I → U u}
open SigmaShortRank (Robust Spans promote)
open SigmaBox (Preserves locus Natural)

open SigmaCorrespondence (Step phi)
variable {j' : Offset u N}
open SigmaLookup (Small)
open SigmaProbes (sample lift form tables determined)
variable [Fintype I] {o y₁ y₂ : ℕ → I → ℚ} {r : ℕ → ℚ}
open SigmaProbes (Fresh)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaProbes (equation)
open SigmaForecast (Source Tested point readAt InBox transition)
variable {b m : ℕ} {C : ℕ → Machine I b} {e f g : ℕ → Duo I}
open SigmaRange (Dash)
variable {a₀ : ℕ → ℕ}

def Match (K : ℕ) (g f : Duo I) :=
  ∃ t : ℚ,Thin (K^2) t ∧ g.2=t • f.2 ∧ f.1=t^2 • g.1

lemma Relates.matching (z : LinearIndependent (Tables l) Z) (p : Relates Z l m g f)
    (a : Small u N plain g) (b : Small u N plain f) :
    ∀ᶠ i in u,Match (width m N i) (g i) (f i) := by
  obtain ⟨t,h,w,e,r⟩ := p
  have v : liftQ u t.rep=t := mk_rep _
  have u₀ : liftQ u (fun i => t.rep i^2)=t^2 := (map_pow (liftQ u) t.rep 2).trans (by rw [v])
  have x : t∈Tables l := h.2
  have d : ∀ᶠ i in u,(g i).2=t.rep i • (f i).2 := by
    apply scaling z (a.map Prod.snd) (b.map Prod.snd) (r:=t.rep)
    · rwa [v]
    rw [v]
    exact e
  have c : ∀ᶠ i in u,(f i).1=t.rep i^2 • (g i).1 := by
    apply scaling z (b.map Prod.fst) (a.map Prod.fst) (r:=fun i => t.rep i^2)
    · rw [u₀];exact pow_mem x _
    rw [u₀]
    exact r
  filter_upwards [w,d,c] with i a₁ a₂ a₃
  exact ⟨_,a₁,a₂,a₃⟩

#print axioms Relates.matching
end
end SigmaPin
