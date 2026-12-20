import SigmaPinPredict
import SigmaExcludeImpossible

/-! Record where each basis element was observed, and promote the joint rule to a power-sized interval. -/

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
open SigmaRepeat (Seed Returns Pattern)
open SigmaForecast (Program)
variable {D : ℕ → ℕ → Duo I}

lemma label (h : x∈SigmaQuint.rows l A Q T) :
    ∃ (t : Option Bool) (b : ℕ → ℕ),Dash u N b ∧
      ∀ᶠ i in u,x.rep i=SigmaRepeat.pick (A i) (Q i) t (b i) := by
  rcases h with rfl|⟨j,_,rfl|rfl⟩
  · refine ⟨none,0,SigmaRange.const l 0,?_⟩
    rw [←map_one (liftQ u)]
    exact eventually_rep_mk u (fun _ => (1:ℚ))
  · exact ⟨some true,j.val,j.property,eventually_rep_mk u (fun i => (A i (j.val i):ℚ))⟩
  exact ⟨some false,j.val,j.property,eventually_rep_mk u (fun i => (Q i (j.val i):ℚ))⟩

theorem Frame.seed (z : Frame l A Q T k Z) (g : ∀ b,Dash u N b → Program l b Z A Q D) :
    ∃ t b m,Seed l A Q Z D t b m := by
  choose t b r a using fun j => label (z.basis.holds j)
  have y : Small u N plain (fun i j => b j i) := SigmaLookup.tuple fun j => (r j).small l
  obtain ⟨m,f⟩ := SigmaRange.power (T:=fun i j =>
    readAt (D i j) (sample Z i) (A i j) (Q i j)) l (fun _ h => (g _ h).works)
  have p := (g 0 (SigmaRange.const l 0)).small
  exact ⟨t,_,m,z.free,r,p.pair y,(eventually_all.mpr a).and f⟩

#print axioms label
#print axioms Frame.seed
end
end SigmaPin
