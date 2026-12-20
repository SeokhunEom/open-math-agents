import SigmaRouteWalk
import SigmaRouteMachine

/-! The denominator and prime size tests select the actual successor up to a controlled ratio. -/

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

lemma Frame.trueNext (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (v : SigmaForecast.Source l (box N) m Z) (s : Setup l (box N) m Z C)
    (a : Small u N plain e) (h : state Z e=point u A Q j.val) :
    ∃ f : ℕ → Duo I,Small u N plain f ∧ state Z f=point u A Q (inc l j).val ∧
      ∀ᶠ i in u,Allows (limit N d i) (C i) (e i) (f i) := by
  obtain ⟨f,t,p,y,out⟩ := s.offer (z.future w v a h)
  have eq : transition (state Z e) (state Z f) := by
    rw [h,p]
    exact hop (j:=j) (j':=inc l j) l w fun _ => rfl
  have r : form (lift u (fun i => (f i).2)) Z = variableAt u (pick Q (inc l j)) :=
    congrArg Prod.snd p
  have q := passed z.free (t.map Prod.snd) (s.listed.map Machine.one) s.one r out
    (primes w (inc l j)).2.2
  refine ⟨f,t,p,?_⟩
  filter_upwards [y,q,(s.transfer a t).mp eq] with i c o a₁
  exact ⟨c.1,c.2,o,a₁⟩

lemma Frame.trial (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (m₀ : 4*d≤ m) (c : Isolated l (width m N) (field l T : Set (U u)))
    (s : Setup l (box N) m Z C) (a : Small u N plain e) (h : state Z e=point u A Q j.val)
    (r : state Z f=point u A Q (inc l j).val)
    (b : Small u N plain g) (p : ∀ᶠ i in u,Allows (limit N d i) (C i) (e i) (g i)) :
    Relates Z l m g f := by
  have v := z.source w (show m≠0 by have := w.pos;omega)
  have t := z.future w v a h
  have x := v.good s (b.map Prod.fst) (p.mono fun _ y => y.1)
  have y := v.good s (b.map Prod.snd) (p.mono fun _ y => y.2.1)
  have o := eligible v s (b.map Prod.snd) (rootBound w.pos m₀ l) (p.mono fun _ y => y.2.2.1)
  have e₀ := (s.transfer a b).mpr (p.mono fun _ y => y.2.2.2)
  rw [h] at e₀
  unfold Relates
  rw [r]
  exact z.compare (j:=j) (j':=inc l j) (x:=(state Z g).1) (y:=(state Z g).2)
    w c (fun _ => rfl) t.2.1 y.1 e₀ o x.2 y.2

theorem Frame.predict (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (m₀ : 4*d≤ m) (c : Isolated l (width m N) (field l T : Set (U u)))
    (s : Setup l (box N) m Z C) (t : Dash u N a₀) (a : Small u N plain e)
    (h : ∀ᶠ i in u,readAt (e i) (sample Z i) (A i (a₀ i)) (Q i (a₀ i))) :
    ∃ f : ℕ → Duo I,Small u N plain f ∧ ∀ᶠ i in u,
      readAt (f i) (sample Z i) (A i (a₀ i+1)) (Q i (a₀ i+1)) ∧
      (C i).laws (equation (C i).one (e i).1 (e i).2 (f i).1 (f i).2) ∧
      Match (width m N i) (select (limit N d) C i (e i)) (f i) := by
  let j : Offset u N := ⟨a₀,t⟩
  have h₀ := (SigmaForecast.read e Z A Q a₀).mpr h
  obtain ⟨f,b,r,p⟩ := z.trueNext (j:=j) w (z.source w (show m≠0 by have := w.pos;omega)) s a h₀
  let g := fun i => select (limit N d) C i (e i)
  have x : Small u N plain (limit N d) := SigmaLookup.table u N plain fun n _ => Nat.nthRoot (2*d) n
  have y : Small u N plain g := ((listed s x).pair a).map fun e => e.1 e.2
  have rel := z.trial (j:=j) w m₀ c s a h₀ r y (p.mono fun _ v => chosen v)
  refine ⟨f,b,?_⟩
  filter_upwards [(SigmaForecast.read f Z A Q (inc l j).val).mp r,p,
    rel.matching z.free y b] with i g₁ g₂ g₃
  exact ⟨g₁,g₂.2.2.2,g₃⟩

lemma correct (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (m₀ : 4*d≤ m) (c : Isolated l (width m N) (field l T : Set (U u)))
    (s : Setup l (box N) m Z C) :
    Correct u N (limit N d) Z (select (limit N d) C) (fun i => (C i).laws)
      (fun i => (C i).one) A Q := by
  intro j b e a h
  obtain ⟨f,t,g⟩ := z.predict w m₀ c s b a h
  refine ⟨f,t,?_⟩
  filter_upwards [g,rootBound w.pos m₀ l] with i p r
  exact ⟨p.1,p.2.1,p.2.2.ratio r⟩

lemma largeAt (w : Window u N d A Q) (t : Dash u N a₀) :
    ∀ᶠ i in u,Large (limit N d i) (A i (a₀ i)) (Q i (a₀ i)) := by
  filter_upwards [w.chain ⟨a₀,t⟩] with i p
  obtain ⟨a,q,_,r,b,g,_⟩ := p.1 (a₀ i) (Nat.le_succ _)
  exact ⟨a,q,b,g,r⟩

theorem Frame.program (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (m₀ : 4*d≤ m) (c : Isolated l (width m N) (field l T : Set (U u))) :
    ∃ D,∀ b,Dash u N b → Program l b Z A Q D := by
  obtain ⟨b,C,s⟩ := z.setup w (show m≠0 by have := w.pos;omega)
  obtain ⟨e,a,p⟩ := z.seedRow w s
  have t : Tendsto (limit N d) u atTop := SigmaPackBox.wide l (by have := w.pos;omega)
  have r : Small u N plain (limit N d) := SigmaLookup.table u N plain fun n _ => Nat.nthRoot (2*d) n
  exact SigmaDriver.run l z.free (z.bounded w) s.valid (s.listed.map Machine.one)
    (one s.one) a p t r (fun _ h => largeAt w h) (listed s r) (correct z w m₀ c s)

#print axioms Frame.trial
#print axioms Frame.predict
#print axioms Frame.program
end
end SigmaRoute
