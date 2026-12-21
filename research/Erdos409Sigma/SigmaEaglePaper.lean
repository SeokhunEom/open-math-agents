import SigmaFalconPaper
import SigmaRepeatAll

/-! One listed program for the complete divisor system over a power-length prefix. -/

/-! All primes admit listed guards for the same seed and pair of slots. -/

namespace SigmaEagle
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]
open SigmaHeron (Plan Reads val low ProdOK)
open SigmaRobin (Layout Picked)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaRobin (Window)
open SigmaFalcon (Engine Run Round input)
open SigmaCrane (keep Path)
open SigmaMinor (Bounded Rich)
open SigmaSwan (Guard)
open SigmaRange (Dash)
variable {S Y : ℕ → Vec I} {G : ℕ → Engine I d} {D E : ℕ → ℕ → Duo I}

def engines (m : ℕ) (V : ℕ → ℕ) (C : ℕ → Machine I d) (S Y : ℕ → Vec I) :=
  fun i => (⟨low m V i,C i,S i,Y i⟩ : Engine I d)

def Guards (w : ℕ) (Z : I → U u) (C : ℕ → Machine I d) (S Y : ℕ → Vec I) :=
  ∀ᶠ i in u,Guard w (C i).laws (sample Z i) (C i).one (S i) (Y i)

structure Data (l : Tendsto V u atTop) (x p : ℕ → ℕ) (T : Set (U u)) (k m : ℕ)
    (Z : I → U u) (C : ℕ → Machine I d) (S Y : ℕ → Vec I) : Prop where
  plan : Plan l x p T k m Z C
  window : Window u V x p m
  seed : Reads l Z S (origin x p)
  listed : Small u V plain Y
  mark : Guards 3 Z C S Y

lemma guard (h : Plan l x p T k m Z C) (t : Reads l Z S (origin x p))
    (r : ℕ) (v : r.Prime) : ∃ Y,Small u V plain Y ∧ Guards r Z C S Y := by
  have : Fact r.Prime := ⟨v⟩
  apply SigmaSwan.universal l r h.frame.free h.bounded h.setup.valid
  · refine ⟨h.setup.listed.map Machine.one,?_⟩
    filter_upwards [SigmaPin.one h.setup.one] with i y
    rw [y,padicNorm.one]
  refine ⟨t.1,?_⟩
  filter_upwards [t.atPoint] with i y
  rw [y]
  exact padicNorm.of_nat _

theorem prepare (h : Plan l x p T k m Z C) (s : Window u V x p m) :
    ∃ S Y,Data l x p T k m Z C S Y := by
  obtain ⟨S,t⟩ := SigmaHeron.offer h.frame.start
  obtain ⟨Y,g,r⟩ := guard h t 3 (by decide)
  exact ⟨S,Y,h,s,t,g,r⟩

#print axioms guard
#print axioms prepare
end
end SigmaEagle

/-! The integer equations on every listed realized prefix satisfy the determinant criterion. -/

namespace SigmaEagle
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]
open SigmaHeron (Plan Reads val low ProdOK)
open SigmaRobin (Layout Picked)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaRobin (Window)
open SigmaFalcon (Engine Run Round input)
open SigmaCrane (keep Path)
open SigmaMinor (Bounded Rich)
open SigmaSwan (Guard)
open SigmaRange (Dash)
variable {S Y : ℕ → Vec I} {G : ℕ → Engine I d} {D E : ℕ → ℕ → Duo I}

abbrev tail (x p : ℕ → ℕ) (i j : ℕ) := x (p i+j)

def Valid (G : ℕ → Engine I d) (Z : I → U u) (x p : ℕ → ℕ) (i j : ℕ)
    (D : ℕ → Duo I) :=
  Run (G i) (sample Z i) (tail x p i) D j ∧ Rich (G i).rule.box (keep D (2*j))

lemma Data.small (t : Data l x p T k m Z C S Y) :
    Small u V plain (engines m V C S Y) :=
  ((SigmaHeron.listed u V m).pair
    (t.plan.setup.listed.pair (t.seed.1.pair t.listed))).map fun z =>
      Engine.mk z.1 z.2.1 z.2.2.1 z.2.2.2

lemma Data.valid (t : Data l x p T k m Z C S Y) (b : Small u V plain D)
    (a : Small u V plain n)
    (r : ∀ᶠ i in u,Run (engines m V C S Y i) (sample Z i) (tail x p i) (D i) (n i)) :
    ∀ᶠ i in u,Valid (engines m V C S Y) Z x p i (n i) (D i) := by
  apply r.and
  have y : ∀ᶠ i in u,Bounded (C i).box (sample Z i) := by
    filter_upwards [t.plan.bounded] with i h
    rw [t.plan.setup.box]
    exact h
  exact SigmaMinor.rich (l:=l) (X:=sample Z) (by rw [SigmaProbes.lift_sample];exact t.plan.frame.free)
    (t.plan.setup.listed.map Machine.box) y _ ((b.pair a).map fun z => keep z.1 (2*z.2))
    (r.mono fun _ z => z.keep)

lemma Data.zero (t : Data l x p T k m Z C S Y) :
    ∀ᶠ i in u,Valid (engines m V C S Y) Z x p i 0 0 :=
  t.valid (n:=0) (D:=0) (table u V plain (fun _ _ => 0)) (table u V plain (fun _ _ => 0))
    (.of_forall fun _ j h => (Nat.not_lt_zero j h).elim)

#print axioms Data.small
#print axioms Data.valid
#print axioms Data.zero
end
end SigmaEagle

/-! For an arbitrary realized rich prefix, find one listed sequence agreeing on its entire length. -/

namespace SigmaEagle
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]
open SigmaHeron (Plan Reads val low ProdOK)
open SigmaRobin (Layout Picked)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaRobin (Window)
open SigmaFalcon (Engine Run Round input)
open SigmaCrane (keep Path)
open SigmaMinor (Bounded Rich)
open SigmaSwan (Guard)
open SigmaRange (Dash)
variable {S Y : ℕ → Vec I} {G : ℕ → Engine I d} {D E : ℕ → ℕ → Duo I}

theorem Data.encode (t : Data l x p T k m Z C S Y)
    (v : ∀ᶠ i in u,Valid (engines m V C S Y) Z x p i (n i) (D i)) :
    ∃ E : ℕ → ℕ → Duo I,Small u V plain E ∧
      ∀ᶠ i in u,Valid (engines m V C S Y) Z x p i (n i) (E i) := by
  let M := engines m V C S Y
  let N i := 2*n i
  have g := SigmaHeron.grows l t.plan.size
  have y := SigmaPin.one t.plan.setup.one
  have a : ∀ᶠ i in u,Path (M i).model (D i) (N i) := by
    filter_upwards [v,y,t.mark,g.eventually (eventually_ge_atTop 3),t.plan.bounded] with i e o w b r
    have q : Bounded (C i).box (sample Z i) := by rw [t.plan.setup.box];exact r
    exact e.1.path o w b q e.2
  have b : SigmaCrane.Guarded u V D N := by
    intro p s
    have : Fact p.Prime := ⟨s⟩
    obtain ⟨W,j,w⟩ := guard t.plan t.seed p s
    refine ⟨W,j,?_⟩
    filter_upwards [v,y,w,g.eventually (eventually_ge_atTop p)] with i e o k d
    exact fun _ h => e.1.unit o k d h
  have z : ∀ᶠ i in u,(M i).model.box≤ V i^5 :=
    .of_forall fun i => (t.plan.setup.box i).le
  refine ⟨_,SigmaCrane.encode (M:=fun i => (M i).model) l z (t.small.map Engine.model) a b,?_⟩
  filter_upwards [v,a] with i h u
  have r : SigmaCrane.Same (D i) (SigmaCrane.recordRow (M i).model (D i) (N i)) (2*n i) :=
    fun j y => (SigmaCrane.recordRowed u y).symm
  exact ⟨h.1.transfer r,r.keep_eq ▸ h.2⟩

#print axioms Data.encode
end
end SigmaEagle

/-! Take a longest rich prefix at each point before selecting its listed encoding. -/

namespace SigmaEagle
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]
open SigmaHeron (Plan Reads val low ProdOK)
open SigmaRobin (Layout Picked)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaRobin (Window)
open SigmaFalcon (Engine Run Round input)
open SigmaCrane (keep Path)
open SigmaMinor (Bounded Rich)
open SigmaSwan (Guard)
open SigmaRange (Dash)
variable {S Y : ℕ → Vec I} {G : ℕ → Engine I d} {D E : ℕ → ℕ → Duo I}

lemma Data.maximal (t : Data l x p T k m Z C S Y) :
    ∃ n : ℕ → ℕ,∃ D : ℕ → ℕ → Duo I,Small u V plain D ∧
      (∀ᶠ i in u,Valid (engines m V C S Y) Z x p i (n i) (D i)) ∧
      ∀ i j E,j≤ V i → Valid (engines m V C S Y) Z x p i j E → j≤ n i := by
  let M := engines m V C S Y
  let P (i j : ℕ) := ∃ E,Valid M Z x p i j E
  let n i := Nat.findGreatest (P i) (V i)
  have z : ∀ᶠ i in u,P i 0 := t.zero.mono fun _ w => ⟨_,w⟩
  have b : ∀ᶠ i in u,P i (n i) :=
    z.mono fun i a => Nat.findGreatest_spec (P:=P i) (Nat.zero_le _) a
  choose! E e using fun i (h : P i (n i)) => h
  obtain ⟨D,f,g⟩ := t.encode (D:=E) (n:=n) (b.mono e)
  exact ⟨n,D,f,g,fun i _ _ y r => Nat.le_findGreatest (P:=P i) y ⟨_,r⟩⟩

lemma Data.input (t : Data l x p T k m Z C S Y)
    (a : Small u V plain D) (b : Small u V plain n)
    (w : ∀ᶠ i in u,Valid (engines m V C S Y) Z x p i (n i) (D i)) :
    Reads l Z (fun i => SigmaFalcon.input (engines m V C S Y i) (D i) (n i)) (current x p n) := by
  refine ⟨(t.small.pair (a.pair b)).map (fun z => SigmaFalcon.input z.1 z.2.1 z.2.2),
    SigmaHeron.read_iff.mpr ?_⟩
  filter_upwards [w,t.seed.atPoint] with i e y
  exact e.1.current y

#print axioms Data.maximal
#print axioms Data.input
end
end SigmaEagle

/-! One listed sequence of rational coefficient pairs works simultaneously at every short horizon. -/

namespace SigmaEagle
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]
open SigmaHeron (Plan Reads val low ProdOK)
open SigmaRobin (Layout Picked)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaRobin (Window)
open SigmaFalcon (Engine Run Round input)
open SigmaCrane (keep Path)
open SigmaMinor (Bounded Rich)
open SigmaSwan (Guard)
open SigmaRange (Dash)
variable {S Y : ℕ → Vec I} {G : ℕ → Engine I d} {D E : ℕ → ℕ → Duo I}

def Program (u : Ultrafilter ℕ) (V x p : ℕ → ℕ)
    (Z : I → U u) (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) :=
  Small u V plain G ∧ Small u V plain D ∧ ∀ j : Offset u V,
    ∀ᶠ i in u,Run (G i) (sample Z i) (tail x p i) (D i) (j.val i)

theorem Data.program (t : Data l x p T k m Z C S Y) :
    ∃ D,Program u V x p Z (engines m V C S Y) D := by
  obtain ⟨n,D,a,b,g⟩ := t.maximal
  have y : ¬Dash u V n := by
    intro s
    have v := s.small l
    obtain ⟨e,f,j,r,w⟩ := SigmaFalcon.extend t.window t.plan ⟨n,s⟩ (t.input a v b)
    have z : Small u V plain (fun i => SigmaFalcon.append (D i) (n i) (e i) (f i)) :=
      ((a.pair v).pair (j.pair r)).map fun x =>
        SigmaFalcon.append x.1.1 x.1.2 x.2.1 x.2.2
    have q := t.valid (n:=n+1) z ((s.succ l).small l) ((b.and w).mono fun _ h => h.1.1.append h.2)
    obtain ⟨i,h,d⟩ := (q.and (s.succ l 1)).exists
    exact Nat.not_succ_le_self _ (g i _ _ (by simpa using d) h)
  refine ⟨D,t.small,a,?_⟩
  intro j
  have e : ∀ᶠ i in u,j.val i≤ n i := by
    by_contra no
    exact y ((show Dash u V j.val from j.property).mono ((Ultrafilter.eventually_not.mpr no).mono fun _ t => (not_le.mp t).le))
  filter_upwards [b,e] with i h p
  exact fun _ w => h.1 _ (w.trans_le p)

#print axioms Program
#print axioms Data.program
end
end SigmaEagle

/-! Uniform cardinality and listed rows at each short position. -/

namespace SigmaEagle
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]
open SigmaHeron (Plan Reads val low ProdOK)
open SigmaRobin (Layout Picked)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaRobin (Window)
open SigmaFalcon (Engine Run Round input)
open SigmaCrane (keep Path)
open SigmaMinor (Bounded Rich)
open SigmaSwan (Guard)
open SigmaRange (Dash)
variable {S Y : ℕ → Vec I} {G : ℕ → Engine I d} {D E : ℕ → ℕ → Duo I}

def divs (G : Engine I d) (D : ℕ → Duo I) (j : ℕ) :=
  SigmaFinch.rows G.rule (D (2*j)) (D (2*j+1))

open SigmaFinch (size twice put single supply rows)

lemma card (G : Engine I d) (D : ℕ → Duo I) (j : ℕ) :
    (divs G D j).card ≤ 32 := by
  let C := G.rule
  let f := D (2*j+1)
  have w (A : Vec I) (R : Finset (Vec I)) : (twice C A R).card ≤ 4*R.card := by
    have i := size C A (put C A R)
    have q := size C A R
    unfold twice
    omega
  have a : (single C f).card ≤ 2 := by
    simpa only [single,card_singleton,mul_one] using size C f.1 {C.one}
  have b : (supply C (D (2*j)) f).card ≤ 8 := by
    have t := w f.2 (single C f)
    unfold supply
    split <;> omega
  exact (w _ _).trans (Nat.mul_le_mul_left 4 b)

lemma Program.listed (s : Program u V x p Z G D) (l : Tendsto V u atTop) (t : Dash u V b) :
    Small u V plain (fun i => divs (G i) (D i) (b i)) :=
  ((s.1.pair s.2.1).pair (t.small l)).map fun a => divs a.1.1 a.1.2 a.2

lemma Program.listed_input (s : Program u V x p Z G D) (l : Tendsto V u atTop) (t : Dash u V b) :
    Small u V plain (fun i => input (G i) (D i) (b i)) :=
  ((s.1.pair s.2.1).pair (t.small l)).map fun a => input a.1.1 a.1.2 a.2

#print axioms card
#print axioms Program.listed
#print axioms Program.listed_input
end
end SigmaEagle

/-! A fixed positive power of the height controls a whole interval, including distinct labels. -/

namespace SigmaEagle
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]
open SigmaHeron (Plan Reads val low ProdOK)
open SigmaRobin (Layout Picked)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaRobin (Window)
open SigmaFalcon (Engine Run Round input)
open SigmaCrane (keep Path)
open SigmaMinor (Bounded Rich)
open SigmaSwan (Guard)
open SigmaRange (Dash)
variable {S Y : ℕ → Vec I} {G : ℕ → Engine I d} {D E : ℕ → ℕ → Duo I}

structure Correct (V x p : ℕ → ℕ) (Z : I → U u)
    (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) (i j : ℕ) : Prop where
  round : Round (G i).low (G i).rule (input (G i) (D i) j) (sample Z i)
    (tail x p i j) (tail x p i (j+1)) (D i (2*j)) (D i (2*j+1))
  injective : Set.InjOn (SigmaFinch.read Z i) (divs (G i) (D i) j)
  bound : tail x p i j ≤ V i^5

lemma Program.correct (s : Program u V x p Z G D) (w : LinearIndependent (Tables l) Z)
    (r : Window u V x p m) (t : Dash u V b) :
    ∀ᶠ i in u,Correct V x p Z G D i (b i) := by
  have g := s.2.2 ⟨b+1,t.succ l⟩
  have v := SigmaFinch.distinct l w (s.listed l t) (c:=32)
    (Eventually.of_forall fun i => card _ _ _)
  obtain ⟨y,e,a⟩ := r.high ⟨b,t⟩
  have f : ∀ᶠ i in u,(y i:ℚ)=tail x p i (b i) := mk_eq_mk.mp a
  filter_upwards [g,v,e,f] with i h q k j
  exact ⟨h _ (Nat.lt_succ_self _),q,(Nat.cast_injective (R:=ℚ) j) ▸ k⟩

theorem Program.interval (s : Program u V x p Z G D) (w : LinearIndependent (Tables l) Z)
    (r : Window u V x p m) :
    ∃ a : ℕ,∀ᶠ i in u,∀ j : ℕ,j^(a+1)≤ V i → Correct V x p Z G D i j :=
  SigmaRepeat.power l fun _ t => s.correct w r t

#print axioms Program.correct
#print axioms Program.interval
end
end SigmaEagle

/-! A listed prediction of the complete divisor sets along a power-length prefix of each mixed run. -/

namespace SigmaEagle
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (constants plain)
open SigmaQuint (Offset span)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaWidePath (Tables)
open SigmaPackBox (Low Fit width)
open SigmaPin (box Isolated Screen Eligible Narrow)
open SigmaProbes (lift form sample tensor)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaViolet (Frame)
variable {u : Ultrafilter ℕ} {V H K p x M a q r : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {z : U u} {j : Offset u V} {d k m : ℕ}
variable {I : Type} {Z : I → U u}
variable {C : ℕ → Machine I d} {A B D : ℕ → Vec I} {e f g : ℕ → Duo I}
variable [Fintype I]
open SigmaHeron (Plan Reads val low ProdOK)
open SigmaRobin (Layout Picked)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaRobin (Window)
open SigmaFalcon (Engine Run Round input)
open SigmaCrane (keep Path)
open SigmaMinor (Bounded Rich)
open SigmaSwan (Guard)
open SigmaRange (Dash)
variable {S Y : ℕ → Vec I} {G : ℕ → Engine I d} {D E : ℕ → ℕ → Duo I}

structure Prediction (l : Tendsto V u atTop) (x p : ℕ → ℕ) (T : Set (U u))
    (k m : ℕ) (Z : I → U u) (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) (a : ℕ) : Prop where
  frame : Frame l x p T k Z
  large : 16≤ m
  cut : ∀ i,(G i).low=low m V i
  program : Program u V x p Z G D
  works : ∀ᶠ i in u,∀ j : ℕ,j^(a+1)≤ V i → Correct V x p Z G D i j

theorem realize (s : SigmaSail.Sample u x V H K p) (miss : ∀ i,¬Squarefree (x i)) :
    ∃ (T : Set (U u)) (k m : ℕ) (I : Type) (_ : Fintype I) (Z : I → U u)
      (d : ℕ) (G : ℕ → Engine I d) (D : ℕ → ℕ → Duo I) (a : ℕ),
      Prediction (SigmaRoute.top (by decide : 0<2) s.top) x p T k m Z G D a := by
  obtain ⟨T,k,I,t,Z,w⟩ := SigmaViolet.sample s miss
  obtain ⟨d,C,h⟩ := SigmaHeron.plan w
  obtain ⟨S,Y,g⟩ := prepare h (SigmaRobin.window s h.size)
  obtain ⟨D,f⟩ := g.program
  obtain ⟨a,b⟩ := f.interval w.free g.window
  exact ⟨T,k,_,I,t,Z,d,_,D,a,w,h.size,fun _ => rfl,f,b⟩

#print axioms realize
end
end SigmaEagle
