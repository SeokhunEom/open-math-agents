import SigmaRouteFrame

/-! Test the next state in the finite-dimensional space over the enlarged level. -/

namespace SigmaRoute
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
open SigmaQuint (origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}
open SigmaTri (val source)
open SigmaQuint (pick next zero)
variable {I : Type} {Z : I → U u}
open SigmaShortRank (Robust Spans promote)
open SigmaBox (Preserves locus Natural)

open SigmaPin (low box den Narrow Eligible Isolated prime_ne ratio robust preserve one Screen
  passed large Allows rule chosen select listed eligible natural inc Relates Match label nonzero)
open SigmaCorrespondence (Step phi)
variable {j' : Offset u N}
open SigmaLookup (Small)
open SigmaProbes (sample lift form tables determined)
variable [Fintype I] {o y₁ y₂ : ℕ → I → ℚ} {r : ℕ → ℚ}
open SigmaProbes (Fresh)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaProbes (equation)
open SigmaForecast (Tested point readAt InBox transition)
variable {b m : ℕ} {C : ℕ → Machine I b} {e f g : ℕ → Duo I}
open SigmaRange (Dash)
variable {a₀ : ℕ → ℕ}
open SigmaRepeat (Seed Returns Pattern)
open SigmaForecast (Program)
variable {D : ℕ → ℕ → Duo I}
open SigmaIndex (Ratio Safe)
open SigmaDriver (Large Edge Correct)

omit [Fintype I] in
lemma Frame.source (g : Frame l A Q T k Z) (w : Window u N d A Q)
    (p : m≠0) : SigmaForecast.Source l (box N) m Z :=
  ⟨g.basis.free,fun i => (natural (g.low w i)).bounded l,p,.of_forall fun _ => le_rfl⟩

lemma Frame.setup (g : Frame l A Q T k Z) (w : Window u N d A Q) (p : m≠0) :
    ∃ b,∃ C : ℕ → Machine I b,Setup l (box N) m Z C := by
  have s := g.source w p
  exact SigmaForecast.setup l s.li (g.low w) s.size p s.high g.basis.one
    (SigmaLookup.table u N plain fun n _ => n^5)

omit [Fintype I] in
lemma Frame.initial (g : Frame l A Q T k Z) (w : Window u N d A Q) :
    InBox l (box N) Z (point u A Q 0) := by
  have h := beginAt g.basis g.captured
  have p := pair l w (zero l)
  exact ⟨⟨h.1,p.1⟩,h.2,p.2⟩

lemma Frame.future (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (v : SigmaForecast.Source l (box N) m Z)
    (a : Small u N plain e) (h : state Z e=point u A Q j.val) :
    InBox l (box N) Z (point u A Q (inc l j).val) := by
  have g := pair l w j
  have f := pair l w (inc l j)
  have a₁ : form (lift u (fun i => (e i).1)) Z=here A j := congrArg Prod.fst h
  have q₁ : form (lift u (fun i => (e i).2)) Z=here Q j := congrArg Prod.snd h
  have p : here A j∈SigmaQuint.span l Z := by
    rw [←a₁]
    apply v.descend (a.map Prod.fst)
    rw [a₁]
    exact (natural g.1).bounded l
  have r : here Q j∈SigmaQuint.span l Z := by
    rw [←q₁]
    apply v.descend (a.map Prod.snd)
    rw [q₁]
    exact (natural g.2).bounded l
  have t := move z.basis w z.captured p r (inc l j).property
  exact ⟨⟨t.1,f.1⟩,t.2,f.2⟩

lemma Frame.bounded (z : Frame l A Q T k Z) (w : Window u N d A Q) :
    ∀ᶠ i in u,SigmaMinor.Bounded (N i^5) (sample Z i) := by
  filter_upwards [eventually_all.mpr (z.low w)] with i h
  intro j
  obtain ⟨a,b,y⟩ := h j
  refine ⟨a,by rw [Int.natAbs_natCast];exact b,?_⟩
  rw [Int.cast_natCast]
  exact y

lemma Frame.seedRow (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (s : Setup l (box N) m Z C) :
    ∃ e : ℕ → Duo I, Small u N plain e ∧
      ∀ᶠ i in u,readAt (e i) (sample Z i) (A i 0) (Q i 0) := by
  obtain ⟨e,t,p,_⟩ := s.offer (z.initial w)
  exact ⟨e,t,(SigmaForecast.read e Z A Q 0).mp p⟩

#print axioms Frame.setup
#print axioms Frame.future
#print axioms Frame.bounded
#print axioms Frame.seedRow
end
end SigmaRoute
