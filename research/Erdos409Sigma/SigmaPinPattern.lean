import SigmaPinSeed

/-! A return with identical instructions forces the rows to obey a single matrix translation. -/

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

lemma Frame.pattern (z : Frame l A Q T k Z) (s : Returns u N A Q)
    (p₀ : ∀ b,Dash u N b → Program l b Z A Q D) :
    ∃ h : ℕ → ℕ,Dash u N h ∧ (∀ᶠ i in u,0< h i) ∧
      ∀ m,Dash u N m → ∀ᶠ i in u,Pattern I (A i) (Q i) (h i) (m i) := by
  obtain ⟨t,b,a₁,g⟩ := z.seed p₀
  obtain ⟨h,r,C,d,p,c,y⟩ := g.pair s
  refine ⟨h,d,p.mono fun _ e => e.1,?_⟩
  intro m a
  have v := SigmaRepeat.allShort (S:=fun i j => D i (j+h i)=SigmaRepeat.applyRows (D i j) (C i))
    (fun _ w => g.matchAt d p c y w) a
  filter_upwards [g.works,v,a (a₁+1)] with j e q w
  exact ⟨D j,C j,SigmaProbes.sample Z j,fun n b => e.2 n
    ((Nat.pow_le_pow_left b _).trans w),q⟩

lemma run (w : Window u N d A Q) (a : Dash u N a₀) :
    ∀ᶠ i in u,SigmaSieve.Chain (limit N d i) (a₀ i) (A i) (Q i) := by
  filter_upwards [w.chain ⟨a₀,a⟩] with i h
  exact ⟨fun j r => h.1 j (Nat.le_succ_of_le r),fun j r => h.2 j (Nat.lt_succ_of_lt r)⟩

#print axioms Frame.pattern
#print axioms run
end
end SigmaPin
