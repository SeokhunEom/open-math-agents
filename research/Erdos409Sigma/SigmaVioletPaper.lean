import SigmaZinniaPaper
import SigmaPinFrame
import SigmaPinChoose
import SigmaTinyLabel
import SigmaTinyGap

/-! A single linear frame for all bounded divisors at captured positions. -/

/-! Capture and height bounds on the squared level. -/

namespace SigmaViolet
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTables (constants plain)
open SigmaQuint (Offset)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaRoute (power)
open SigmaBox (Natural locus)
open SigmaShortRank (Robust promote)
open SigmaWidePath (Tables)
open IntermediateField
variable {u : Ultrafilter ℕ} {V H K p x M : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T R W : Set (U u)}
variable {z : U u} {j : Offset u V} {d k : ℕ}

structure Source (l : Tendsto V u atTop) (x p : ℕ → ℕ) (T : Set (U u)) : Prop where
  finite : T.Finite
  first : N u (origin x p)∈field l T
  push : ∀ j : Offset u V,N u (current x p j.val)∈field l T →
    outputs u x p j.val ⊆ (field l T : Set (U u))
  size : ∀ j : Offset u V,∀ z∈outputs u x p j.val,Natural u V z

theorem source (s : Sample u x V H K p) (miss : ∀ i,¬Squarefree (x i)) :
    ∃ T,Source (SigmaRoute.top (by decide : 0< 2) s.top) x p T := by
  have a : 0<2 := by decide
  obtain ⟨T,t,b,c⟩ := SigmaZinnia.capture s miss
  refine ⟨T,t,(SigmaRoute.field_power a s.top).mpr b,?_,?_⟩
  · intro j h z e
    exact (SigmaRoute.field_power a s.top).mpr
      (c ⟨j.val,(SigmaRoute.short a).mp j.property⟩ ((SigmaRoute.field_power a s.top).mp h) e)
  intro j z e
  obtain ⟨f,rfl,g⟩ := SigmaDahlia.output s
    (j:=⟨j.val,(SigmaRoute.short a).mp j.property⟩) e
  refine ⟨f,?_,rfl⟩
  filter_upwards [g,s.top.eventually (eventually_ge_atTop 1)] with i h b
  change f i≤(V i^2)^5
  rw [←pow_mul]
  exact h.trans (Nat.pow_le_pow_right b (by decide))

#print axioms source
end
end SigmaViolet

/-! Represent the state, its divisors and the next state by observations. -/

namespace SigmaViolet
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTables (constants plain)
open SigmaQuint (Offset)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaRoute (power)
open SigmaBox (Natural locus)
open SigmaShortRank (Robust promote)
open SigmaWidePath (Tables)
open IntermediateField
variable {u : Ultrafilter ℕ} {V H K p x M : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T R W : Set (U u)}
variable {z : U u} {j : Offset u V} {d k : ℕ}

def rows (l : Tendsto V u atTop) (x p : ℕ → ℕ) (T : Set (U u)) :=
  {z | ∃ j : Offset u V,N u (current x p j.val)∈field l T ∧ z∈outputs u x p j.val}

lemma see (l : Tendsto V u atTop) (x p : ℕ → ℕ) (j : Offset u V)
    (m : N u (current x p j.val)∈field l T) (z : ℕ → ℕ)
    (e : ∀ᶠ i in u,z i∣current x p j.val i) : N u z∈rows l x p T :=
  ⟨j,m,.inr ⟨z,rfl,e⟩⟩

lemma Source.start (s : Source l x p T) : N u (origin x p)∈rows l x p T :=
  see l x p (SigmaQuint.zero l) s.first _ (.of_forall fun _ => dvd_refl _)

lemma Source.unit (s : Source l x p T) : 1∈rows l x p T := by
  have e := see l x p (SigmaQuint.zero l) (T:=T) s.first (fun _ => 1)
    (.of_forall fun _ => one_dvd _)
  unfold N at e
  simp only [Nat.cast_one] at e
  rw [←map_one (liftQ u)]
  exact e

lemma Source.inside (s : Source l x p T) : rows l x p T ⊆ locus l T := by
  rintro z ⟨j,t,e⟩
  exact ⟨s.push j t e,s.size j z e⟩

#print axioms see
#print axioms Source.start
#print axioms Source.unit
#print axioms Source.inside
end
end SigmaViolet

/-! Choose generators among polynomially bounded natural observations. -/

namespace SigmaViolet
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTables (constants plain)
open SigmaQuint (Offset)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaRoute (power)
open SigmaBox (Natural locus)
open SigmaShortRank (Robust promote)
open SigmaWidePath (Tables)
open IntermediateField
variable {u : Ultrafilter ℕ} {V H K p x M : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T R W : Set (U u)}
variable {z : U u} {j : Offset u V} {d k : ℕ}

theorem Source.reduce (s : Source l x p T) :
    ∃ R : Set (U u),Source l x p R ∧ ∀ z∈R,Natural u V z := by
  let C := (constants l).toIntermediateField
    (fun _ : ℚ => SubfieldClass.ratCast_mem _ _)
  have a : rows l x p T ⊆ ((adjoin C T).acl : Set (U u)) := fun _ e =>
    (s.inside e).1
  obtain ⟨R,t,b,c⟩ := SigmaHarbor.finite_over (E:=C) s.finite a
  have g : field l R ≤ field l T := by
    have e : adjoin (constants l) R ≤ field l T :=
      adjoin_le_iff.mpr (fun _ h => (s.inside (b h)).1)
    exact (acl_mono e).trans (le_of_eq (acl_acl _))
  refine ⟨R,⟨t,c s.start,?_,s.size⟩,fun _ h => (s.inside (b h)).2⟩
  intro j h z e
  exact c ⟨j,g h,e⟩

#print axioms Source.reduce
end
end SigmaViolet

/-! A finite basis of actual observations that remains free over arbitrary table entries. -/

namespace SigmaViolet
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTables (constants plain)
open SigmaQuint (Offset)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaRoute (power)
open SigmaBox (Natural locus)
open SigmaShortRank (Robust promote)
open SigmaWidePath (Tables)
open IntermediateField
variable {u : Ultrafilter ℕ} {V H K p x M : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T R W : Set (U u)}
variable {z : U u} {j : Offset u V} {d k : ℕ}
open SigmaQuint (span)
variable {I : Type} {Z : I → U u}

structure Frame (l : Tendsto V u atTop) (x p : ℕ → ℕ) (T : Set (U u))
    (k : ℕ) (Z : I → U u) : Prop where
  src : Source l x p T
  gen : ∀ z∈T,Natural u V z
  stable : Robust l (field l T : Set (U u)) k
  free : LinearIndependent (Tables l) Z
  holds : ∀ i,Z i∈rows l x p T
  covers : ∀ z∈rows l x p T,z∈span l Z

theorem frame (s : Source l x p T) :
    ∃ (R : Set (U u)) (k : ℕ) (I : Type) (_ : Fintype I) (Z : I → U u),
      Frame l x p R k Z := by
  obtain ⟨R,a,b⟩ := s.reduce
  obtain ⟨k,r⟩ := SigmaPin.robust l a.finite b
  obtain ⟨D,e,w,h⟩ := exists_linearIndependent (constants l) (rows l x p R)
  let P := Submodule.span (constants l) (locus l R)
  have : FiniteDimensional (constants l) P :=
    SigmaBox.finite_locus l a.finite b (SigmaPin.preserve r)
  let f : D → P := fun i => ⟨i.val,Submodule.subset_span (a.inside (e i.property))⟩
  have g : LinearIndependent (constants l) f := LinearIndependent.of_comp P.subtype h
  have := g.finite
  refine ⟨R,k,D,Fintype.ofFinite D,Subtype.val,a,b,r,?_,fun i => e i.property,?_⟩
  · exact promote l (fun i => (a.inside (e i.property)).2.bounded l) h
  intro z hz
  unfold span
  rw [Subtype.range_coe,w]
  exact Submodule.subset_span hz

#print axioms frame
end
end SigmaViolet

/-! One common linear space is closed forward at every admissible offset. -/

namespace SigmaViolet
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTables (constants plain)
open SigmaQuint (Offset)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaRoute (power)
open SigmaBox (Natural locus)
open SigmaShortRank (Robust promote)
open SigmaWidePath (Tables)
open IntermediateField
variable {u : Ultrafilter ℕ} {V H K p x M : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T R W : Set (U u)}
variable {z : U u} {j : Offset u V} {d k : ℕ}
open SigmaQuint (span)
variable {I : Type} {Z : I → U u}

lemma Frame.low (f : Frame l x p T k Z) (i : I) :
    SigmaPackBox.Low u (SigmaPin.box V) (Z i) :=
  SigmaPin.low (f.src.inside (f.holds i)).2

lemma Frame.inside (f : Frame l x p T k Z) (e : z∈span l Z) : z∈field l T :=
  SigmaBox.combination (fun i => f.src.inside (f.holds i)) e

lemma Frame.unit (f : Frame l x p T k Z) : 1∈span l Z := f.covers _ f.src.unit

lemma Frame.start (f : Frame l x p T k Z) : N u (origin x p)∈span l Z :=
  f.covers _ f.src.start

lemma Frame.next (f : Frame l x p T k Z) (j : Offset u V)
    (e : N u (current x p j.val)∈span l Z) : N u (after x p j.val)∈span l Z :=
  f.covers _ ⟨j,f.inside e,.inl rfl⟩

lemma Frame.divisor (f : Frame l x p T k Z) (j : Offset u V)
    (e : N u (current x p j.val)∈span l Z)
    (b : ∀ᶠ i in u,M i∣current x p j.val i) : N u M∈span l Z :=
  f.covers _ (see l x p j (f.inside e) M b)

#print axioms Frame.low
#print axioms Frame.inside
#print axioms Frame.unit
#print axioms Frame.start
#print axioms Frame.next
#print axioms Frame.divisor
end
end SigmaViolet

/-! Small positive fractions in the auxiliary field are necessarily table constants. -/

namespace SigmaViolet
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTables (constants plain)
open SigmaQuint (Offset)
open SigmaIris (current after outputs)
open SigmaBay (origin)
open SigmaTri (field)
open SigmaRoute (power)
open SigmaBox (Natural locus)
open SigmaShortRank (Robust promote)
open SigmaWidePath (Tables)
open IntermediateField
variable {u : Ultrafilter ℕ} {V H K p x M : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T R W : Set (U u)}
variable {z : U u} {j : Offset u V} {d k : ℕ}
open SigmaQuint (span)
variable {I : Type} {Z : I → U u}

lemma Frame.isolated (f : Frame l x p T k Z) :
    SigmaPin.Isolated l (SigmaPackBox.width (SigmaTiny.order k) V)
      (field l T : Set (U u)) := by
  intro z h e
  obtain ⟨a,q,p,r,g⟩ := e.label l
  have m := SigmaTiny.label p r
  have w : z∈Tables l := SigmaTiny.read f.stable (one_mem (field l T)) h m g
  exact ⟨SigmaBox.algebraic_small l f.gen h,w⟩

theorem sample (s : Sample u x V H K p) (miss : ∀ i,¬Squarefree (x i)) :
    ∃ (R : Set (U u)) (k : ℕ) (I : Type) (_ : Fintype I) (Z : I → U u),
      Frame (SigmaRoute.top (by decide : 0< 2) s.top) x p R k Z := by
  obtain ⟨T,a⟩ := source s miss
  exact frame a

#print axioms Frame.isolated
#print axioms sample
end
end SigmaViolet
