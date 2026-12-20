import SigmaRoutePredict
import SigmaRouteExclude

/-! No system of prime pairs with a broad initial value, short returns and a fixed polynomial height bound. -/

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

lemma narrower (l : Tendsto N u atTop) (p : 0< k) (a : k≤ m) :
    ∀ᶠ i in u,width m N i ≤ width k N i := by
  have q : m≠0 := by omega
  filter_upwards [(SigmaPackBox.wide l q).eventually (eventually_ge_atTop 1)] with i h
  exact (Nat.le_nthRoot_iff p.ne').mpr
    ((Nat.pow_le_pow_right h a).trans (Nat.pow_nthRoot_le (.inl q)))

omit [Fintype I] in
lemma Frame.isolated (z : Frame l A Q T k Z) (t : SigmaTiny.order k ≤ m) :
    Isolated l (width m N) (field l T : Set (U u)) := by
  intro x h e
  obtain ⟨a,q,p,r,g⟩ := e.label l
  have v := narrower l (show 0< SigmaTiny.order k by unfold SigmaTiny.order;omega) t
  have b := SigmaTiny.label (k:=k)
    ((p.and v).mono fun _ y => ⟨y.1.1,y.1.2.trans (Nat.pow_le_pow_left y.2 _)⟩)
    ((r.and v).mono fun _ y => ⟨y.1.1,y.1.2.trans (Nat.pow_le_pow_left y.2 _)⟩)
  have j : x∈Tables l := SigmaTiny.read z.stable (one_mem (field l T)) h b g
  exact ⟨SigmaBox.algebraic_small l z.captured.natural h,j⟩

theorem exclude (l : Tendsto N u atTop) (w : Window u N d A Q)
    (r : Returns u N A Q) : False := by
  obtain ⟨T,k,I,i,Z,z⟩ := frame l w
  obtain ⟨_,p⟩ := z.program w (le_max_left (4*d) (SigmaTiny.order k))
    (z.isolated (le_max_right _ _))
  exact z.impossible w r p

theorem Source.impossible (l : Tendsto N u atTop) (w : Source u N d A Q)
    (r : Returns u N A Q) : False :=
  exclude (top w.pos l) (w.window l) (returns w.pos r)

#print axioms Frame.isolated
#print axioms exclude
#print axioms Source.impossible
end
end SigmaRoute
