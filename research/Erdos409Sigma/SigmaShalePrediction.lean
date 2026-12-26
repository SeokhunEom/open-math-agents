import SigmaShaleRun
import SigmaHarbourPredict

/-! The maximal rich prefix must cover every short horizon. Its encoding
uses the same real sign witness throughout that prefix. -/

namespace SigmaHolm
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
open SigmaEagle (tail)
variable {c h : ℕ} {R S : ℕ → Finset (Vec I)} {b n : ℕ → ℕ}
open SigmaShale (Window)
open SigmaHarbourPacket (Round)
open SigmaCairn (keep Path)
open SigmaMinor (Bounded Rich)
open SigmaSwan (Guard)
open SigmaRange (Dash)
variable {S : ℕ → Vec I} {Y : ℕ → I → ℝ} {G : ℕ → Engine I d} {D E : ℕ → ℕ → Duo I}

def engines (m : ℕ) (V : ℕ → ℕ) (C : ℕ → Machine I d) (S : ℕ → Vec I) (Y : ℕ → I → ℝ) :=
  fun i => (⟨low m V i,C i,S i,Y i⟩ : Engine I d)

structure Data (l : Tendsto V u atTop) (x p : ℕ → ℕ) (T : Set (U u)) (k m : ℕ)
    (Z : I → U u) (C : ℕ → Machine I d) (S : ℕ → Vec I) (Y : ℕ → I → ℝ) : Prop where
  plan : Plan l x p T k m Z C
  window : Window u V x p m
  seed : Reads l Z S (origin x p)
  listed : Small u V plain Y
  mark : ∀ᶠ i in u,SigmaCairn.Guard (C i).laws (sample Z i) (C i).one (S i) (Y i)

def Valid (G : ℕ → Engine I d) (Z : I → U u) (x p : ℕ → ℕ) (i j : ℕ)
    (D : ℕ → Duo I) :=
  Run (G i) (sample Z i) (tail x p i) D j ∧ Rich (G i).rule.box (keep D (3*j))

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
    (t.plan.setup.listed.map Machine.box) y _ ((b.pair a).map fun z => keep z.1 (3*z.2))
    (r.mono fun _ z => z.keep)

lemma Data.zero (t : Data l x p T k m Z C S Y) :
    ∀ᶠ i in u,Valid (engines m V C S Y) Z x p i 0 0 :=
  t.valid (n:=0) (D:=0) (table u V plain (fun _ _ => 0)) (table u V plain (fun _ _ => 0))
    (.of_forall fun _ j h => (Nat.not_lt_zero j h).elim)

theorem Data.encode (t : Data l x p T k m Z C S Y)
    (v : ∀ᶠ i in u,Valid (engines m V C S Y) Z x p i (n i) (D i)) :
    ∃ E : ℕ → ℕ → Duo I,Small u V plain E ∧
      ∀ᶠ i in u,Valid (engines m V C S Y) Z x p i (n i) (E i) := by
  let M := engines m V C S Y
  let N i := 3*n i
  have g := SigmaHeron.grows l t.plan.size
  have y := SigmaPin.one t.plan.setup.one
  have a : ∀ᶠ i in u,Path (M i).model (D i) (N i) := by
    filter_upwards [v,y,t.mark,t.plan.bounded] with i e o w r
    have q : Bounded (C i).box (sample Z i) := by rw [t.plan.setup.box];exact r
    exact e.1.path o w q e.2
  have b : SigmaCairn.Guarded u V D N := by
    intro p s
    have : Fact p.Prime := ⟨s⟩
    obtain ⟨W,j,w⟩ := SigmaEagle.guard t.plan t.seed p s
    refine ⟨W,j,?_⟩
    filter_upwards [v,y,w,g.eventually (eventually_ge_atTop p)] with i e o k d
    exact fun _ h => e.1.unit o k d h
  have z : ∀ᶠ i in u,(M i).model.box≤ V i^5 :=
    .of_forall fun i => (t.plan.setup.box i).le
  refine ⟨_,SigmaCairn.encode (M:=fun i => (M i).model) l z (t.small.map Engine.model) a b,?_⟩
  filter_upwards [v,a] with i h u
  have r : SigmaCairn.Same (D i) (SigmaCairn.recordRow (M i).model (D i) (N i)) (3*n i) :=
    fun j y => (SigmaCairn.recordRowed u y).symm
  exact ⟨h.1.transfer r,r.keep_eq ▸ h.2⟩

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
    Reads l Z (fun i => SigmaHolm.input (engines m V C S Y i) (D i) (n i)) (current x p n) := by
  refine ⟨(t.small.pair (a.pair b)).map (fun z => SigmaHolm.input z.1 z.2.1 z.2.2),
    SigmaHeron.read_iff.mpr ?_⟩
  filter_upwards [w,t.seed.atPoint] with i e y
  exact e.1.current y

theorem Data.program (t : Data l x p T k m Z C S Y) :
    ∃ D,Program u V x p Z (engines m V C S Y) D := by
  obtain ⟨n,D,a,b,g⟩ := t.maximal
  have y : ¬Dash u V n := by
    intro s
    have v := s.small l
    obtain ⟨e,f,g₀,j,r,c,w⟩ := SigmaHarbourPacket.extend_of t.window t.plan ⟨n,s⟩ (t.input a v b)
      (SigmaShale.align t.window t.plan ⟨n,s⟩ (t.input a v b))
    have z : Small u V plain (fun i => SigmaHolm.append (D i) (n i) (e i) (f i) (g₀ i)) :=
      ((a.pair v).pair (j.pair (r.pair c))).map fun x =>
        SigmaHolm.append x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2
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


#print axioms engines
#print axioms Data
#print axioms Valid
#print axioms Data.small
#print axioms Data.valid
#print axioms Data.zero
#print axioms Data.encode
#print axioms Data.maximal
#print axioms Data.input
#print axioms Data.program

end
end SigmaHolm

