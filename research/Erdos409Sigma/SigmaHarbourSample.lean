import SigmaCragAll
import SigmaOutcropAll

/-! A rough window at the ninth-power cutoff and a scale-preserving
return of short labels. -/

namespace SigmaHarbour
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (Small)
open SigmaRange (Dash)
open SigmaGaps (lag Later Apart spread intervals shorter occurs)
open SigmaHeavy (Rough Simple Balanced)
variable {u : Ultrafilter ℕ} {M H C x p m : ℕ → ℕ}
variable {I : Type} {c : ℕ → I} {P : ℕ → Prop}

structure Sample (u : Ultrafilter ℕ) (x M H C p : ℕ → ℕ) : Prop where
  chain : Chain x
  top : Tendsto M u atTop
  full : Full u M
  long : Tendsto H u atTop
  scale : ∃ k : ℕ,0< k ∧ ∀ i,M i=H i^k
  same : ∀ i j,M i=M j → C i=C j
  inject : ∀ i j,M i=M j → p i=p j → i=j
  band : ∀ᶠ i in u,C i≤ p i ∧ p i< C i+M i
  run : ∀ᶠ i in u,∀ j< H i,SigmaHeavy.Rough (M i) (x (p i+j)) ∧ x (p i+j)≤ M i^9

lemma Sample.shrink (s : Sample u x M H C p) (v : Dash u M m) : Dash u H m := by
  obtain ⟨k,g,e⟩ := s.scale
  intro d
  filter_upwards [v (d*k)] with i t
  rw [pow_mul,e] at t
  exact (Nat.pow_le_pow_iff_left g.ne').mp t

lemma Sample.walk (s : Sample u x M H C p) (v : Dash u M m) :
    ∀ᶠ i in u,SigmaHeavy.Rough (M i) (x (p i+m i)) ∧ x (p i+m i)≤ M i^9 := by
  filter_upwards [s.run,shorter s.long (s.shrink v)] with i j k
  exact j (m i) k

theorem Sample.returns (s : Sample u x M H C p) (v : Small u M plain c) (t : ∀ᶠ i in u,P i) :
    ∃ h f : ℕ → ℕ,Dash u M h ∧
      ∀ᶠ i in u,0< h i ∧ P (f i) ∧ M (f i)=M i ∧ c (f i)=c i ∧ p (f i)=p i+h i := by
  let Q i := P i ∧ C i ≤ p i
  let b := lag M p Q c
  have q : Apart M c Q (fun i => p i-C i) b := by
    intro i j a r l e z
    have y := s.same i j l
    have d : p i+b i≤ p j ∨ p j+b j≤ p i := intervals s.inject i j a r l e z
    have w := a.2
    have h := r.2
    dsimp only
    omega
  have g : Dash u M b := by
    apply spread (C:=1) s.top s.full v q
    filter_upwards [t,s.band] with i a h
    exact ⟨⟨a,h.1⟩,by omega⟩
  have j : ∀ᶠ i in u,Later M p Q c i (b i) := (shorter s.top g).mono fun _ => occurs
  choose! f a y z r using fun i (t : Later M p Q c i (b i)) => t.2
  exact ⟨b,f,g,j.mono fun i e => ⟨e.1,(a i e).1,y i e,z i e,r i e⟩⟩

open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaQuint (Offset)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaViolet (Source)
open SigmaDahlia (Capture)
variable {V K : ℕ → ℕ} {j : Offset u V} {z : U u}

lemma start (s : Sample u x V H K p) :
    ∀ᶠ i in u,0 < origin x p i ∧ origin x p i ≤ V i^9 := by
  filter_upwards [s.walk (SigmaRange.const s.top 0)] with i e
  exact ⟨lt_trans zero_lt_one (s.chain.gt _),by simpa using e.2⟩

lemma bounded (s : Sample u x V H K p) : SigmaPeony.Bounded u V := by
  refine ⟨{i | x (p i)≤ V i^9},Ultrafilter.mem_coe.mp ((start s).mono fun _ e => e.2),?_⟩
  intro n
  let Y := {i | x (p i)≤ V i^9 ∧ V i=n}
  have e (i : Y) : p i.val< n^9+1 := by
    have g := i.property.1
    rw [i.property.2] at g
    have a := s.chain.inc.id_le (p i.val)
    exact Nat.lt_succ_of_le (a.trans g)
  let f : Y → Fin (n^9+1) := fun i => ⟨_,e i⟩
  have b : Function.Injective f := by
    intro a b t
    exact Subtype.ext (s.inject _ _ (a.property.2.trans b.property.2.symm) (congrArg Fin.val t))
  exact Set.finite_coe_iff.mp (Finite.of_injective f b)

lemma size (s : Sample u x V H K p) (j : Offset u V) :
    ∀ᶠ i in u,0< current x p j.val i ∧ current x p j.val i≤ V i^9 ∧
      after x p j.val i≤ V i^9 := by
  have d : Dash u V j.val := j.property
  filter_upwards [s.walk d,s.walk (d.succ s.top)] with i t h
  refine ⟨lt_trans zero_lt_one (s.chain.gt _),t.2,?_⟩
  rw [after,add_assoc];exact h.2

lemma shapes (s : Sample u x V H K p) (t : Dash u V m) :
    ∀ᶠ i in u,Rough (V i) (current x p m i) ∧
      (Simple (current x p m i) ∨ Balanced (V i) (V i^9) (current x p m i) ∨
        SigmaOutcrop.Seven (V i) (current x p m i)) := by
  filter_upwards [s.walk t,s.walk (t.succ s.top),s.top.eventually (eventually_ge_atTop 3)] with i a b v
  refine ⟨a.1,SigmaOutcrop.classify (x:=x) (i:=p i+m i) s.chain v a.1 ?_ a.2⟩
  rw [add_assoc];exact b.1

lemma output (s : Sample u x V H K p) (e : z∈outputs u x p j.val) :
    ∃ a : ℕ → ℕ,N u a=z ∧ ∀ᶠ i in u,a i≤ V i^9 := by
  rcases e with rfl|⟨a,rfl,h⟩
  · exact ⟨_,rfl,(size s j).mono fun _ h => h.2.2⟩
  exact ⟨a,rfl,(h.and (size s j)).mono fun _ v =>
    (Nat.le_of_dvd v.2.1 v.1).trans v.2.2.1⟩

theorem source (s : Sample u x V H K p) (h : Capture s.top x p) :
    ∃ T,Source (SigmaRoute.top (by decide : 0< 2) s.top) x p T := by
  have a : 0<2 := by decide
  obtain ⟨T,t,b,c⟩ := h
  refine ⟨T,t,(SigmaRoute.field_power a s.top).mpr b,?_,?_⟩
  · intro j h z e
    exact (SigmaRoute.field_power a s.top).mpr
      (c ⟨j.val,(SigmaRoute.short a).mp j.property⟩ ((SigmaRoute.field_power a s.top).mp h) e)
  intro j z e
  obtain ⟨f,rfl,g⟩ := output s
    (j:=⟨j.val,(SigmaRoute.short a).mp j.property⟩) e
  refine ⟨f,?_,rfl⟩
  filter_upwards [g,s.top.eventually (eventually_ge_atTop 1)] with i h b
  change f i≤(V i^2)^5
  rw [←pow_mul]
  exact h.trans (Nat.pow_le_pow_right b (by decide))

#print axioms Sample.mk
#print axioms Sample.shrink
#print axioms Sample.walk
#print axioms Sample.returns
#print axioms start
#print axioms bounded
#print axioms size
#print axioms shapes
#print axioms output
#print axioms source

end
end SigmaHarbour
