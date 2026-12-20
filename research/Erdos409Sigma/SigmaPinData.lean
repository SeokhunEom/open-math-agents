import SigmaPinRule

/-! The observed basis supplies the height and independence conditions for a finite machine. -/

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

lemma natural (h : Low u (box N) x) : Natural u N x := by
  have y (i) (a : SigmaPackBox.small (box N i) (x.rep i)) :
      ∃ m : ℕ,m≤ N i^5 ∧ x.rep i=m := a
  choose! f t e using y
  refine ⟨f,h.mono fun i b => t i b,?_⟩
  exact (show variableAt u f=liftQ u x.rep from
    mk_eq_mk.mpr (h.mono fun i b => (e i b).symm)).trans (mk_rep _)

omit [Fintype I] in
lemma Frame.source (g : Frame l A Q T k Z) (w : Window u N d A Q)
    (p : m≠0) : Source l (box N) m Z :=
  ⟨g.basis.free,fun i => (natural (g.low w i)).bounded l,p,.of_forall fun _ => le_rfl⟩

lemma Frame.setup (g : Frame l A Q T k Z) (w : Window u N d A Q) (p : m≠0) :
    ∃ b,∃ C : ℕ → Machine I b,Setup l (box N) m Z C := by
  have s := g.source w p
  exact SigmaForecast.setup l s.li (g.low w) s.size p s.high g.basis.one
    (SigmaLookup.table u N plain fun n _ => n^5)

omit [Fintype I] in
lemma Frame.initial (g : Frame l A Q T k Z) (w : Window u N d A Q) :
    InBox l (box N) Z (point u A Q 0) := by
  have h := g.basis.beginAt g.captured
  have p := pair l w (zero l)
  exact ⟨⟨h.1,p.1⟩,h.2,p.2⟩

#print axioms natural
#print axioms Frame.source
#print axioms Frame.setup
#print axioms Frame.initial
end
end SigmaPin
