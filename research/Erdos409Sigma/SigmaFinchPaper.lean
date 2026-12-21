import SigmaRobinPaper

/-! Recover every divisor and the successor by a deterministic rule. -/

/-! Uniform tests on all entries of a bounded listed set can be checked against listed selectors. -/

namespace SigmaFinch
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open SigmaTables (plain)
variable {u : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {α : Type} [Inhabited α] {c : ℕ} {s : ℕ → Finset α} {y : ℕ → α}

lemma select (l : Tendsto V u atTop) (t : Small u V plain s)
    (h : ∀ᶠ i in u,(s i).card ≤ c) (e : ∀ᶠ i in u,y i∈s i) :
    Small u V plain y := by
  choose F g using SigmaCrane.enumerate (α:=α)
  apply SigmaCoarse.name
  intro k _
  refine ⟨_,t.map F,?_⟩
  filter_upwards [e,h,l.eventually (eventually_ge_atTop (c^k))] with i v b a
  obtain ⟨j,p,q⟩ := g _ _ v
  exact ⟨j,(Nat.pow_le_pow_left (Nat.succ_le_of_lt (p.trans_le b)) k).trans a,q⟩

lemma every (l : Tendsto V u atTop) (t : Small u V plain s)
    (h : ∀ᶠ i in u,(s i).card ≤ c) (P : ℕ → α → Prop)
    (v : ∀ y,Small u V plain y → (∀ᶠ i in u,y i∈s i) → ∀ᶠ i in u,P i (y i)) :
    ∀ᶠ i in u,∀ a∈s i,P i a := by
  by_contra e
  have b : ∀ᶠ i in u,∃ a∈s i,¬P i a :=
    (Ultrafilter.eventually_not.mpr e).mono fun _ g => by push Not at g;exact g
  choose! y w g using fun i (a : ∃ d∈s i,¬P i d) => a
  have r := b.mono w
  obtain ⟨i,m,q⟩ := ((v y (select l t h r) r).and (b.mono g)).exists
  exact q m

#print axioms select
#print axioms every
end
end SigmaFinch

/-! Evaluation distinguishes every pair in a bounded list of coefficient vectors. -/

namespace SigmaFinch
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

abbrev read (Z : I → U u) (i : ℕ) (e : Vec I) := form e (sample Z i)

lemma listed_eq (h : LinearIndependent (Tables l) Z)
    (a : Small u V plain A) (b : Small u V plain B) :
    ∀ᶠ i in u,read Z i (A i)=read Z i (B i) → A i=B i := by
  by_cases s : ∀ᶠ i in u,read Z i (A i)=read Z i (B i)
  · have e : val Z A=val Z B := by
      rw [←SigmaHeron.lift_val,←SigmaHeron.lift_val]
      exact mk_eq_mk.mpr s
    exact (SigmaHeron.vector_eq h a b e).mono fun _ v _ => v
  exact (Ultrafilter.eventually_not.mpr s).mono fun _ w t => (w t).elim

lemma distinct (l : Tendsto V u atTop) (w : LinearIndependent (Tables l) Z)
    (t : Small u V plain R) (d : ∀ᶠ i in u,(R i).card ≤ c) :
    ∀ᶠ i in u,Set.InjOn (read Z i) (R i) := by
  have v : ∀ᶠ i in u,∀ a∈R i,∀ b∈R i,read Z i a=read Z i b → a=b := by
    apply every l t d
    intro A a _
    apply every l t d
    exact fun B b _ => listed_eq w a b
  exact v.mono fun _ r _ y _ z => r _ y _ z

#print axioms listed_eq
#print axioms distinct
end
end SigmaFinch

/-! Compute product rows by a listed rule whenever the product belongs to the span. -/

namespace SigmaFinch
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

def times (C : Machine I d) (A B : Vec I) :=
  if h : ∃ v,ProdOK C v A B then h.choose else 0

omit [Fintype I] in
lemma ok {C : Machine I d} {A B D : Vec I} (s : ProdOK C D A B) :
    ProdOK C (times C A B) A B := by
  have t : ∃ v,ProdOK C v A B := ⟨D,s⟩
  rw [times,dite_eq_left t]
  exact t.choose_spec

lemma listed_times (h : Plan l x p T k m Z C) (a : Small u V plain A)
    (b : Small u V plain B) : Small u V plain (fun i => times (C i) (A i) (B i)) :=
  (h.setup.listed.pair (a.pair b)).map fun z => times z.1 z.2.1 z.2.2

lemma correct (h : Plan l x p T k m Z C) (w : Reads l Z A a) (y : Reads l Z B b)
    (s : N u (fun i => a i*b i)∈span l Z) :
    ∀ᶠ i in u,read Z i (times (C i) (A i) (B i))=(↑(a i*b i) : ℚ) := by
  obtain ⟨D,g⟩ := SigmaHeron.offer s
  have c : val Z A*val Z B=val Z D := by rw [w.2,y.2,g.2,N_mul]
  have e := ((h.product g.1 w.1 y.1).mpr c).mono fun _ t => ok t
  have v := (h.product (listed_times h w.1 y.1) w.1 y.1).mp e
  exact SigmaHeron.read_iff.mp (v.symm.trans (c.trans g.2))

#print axioms ok
#print axioms listed_times
#print axioms correct
end
end SigmaFinch

/-! Adjoining a prime multiplies the divisor list and takes a union, even for repeated factors. -/

namespace SigmaFinch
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

def Displays (t : Vec I → ℚ) (R : Finset (Vec I)) (n : ℕ) :=
  (∀ v∈R,∃ d : ℕ,d∣n ∧ t v=d) ∧ ∀ d : ℕ,d∣n → ∃ v∈R,t v=d

def put (C : Machine I d) (A : Vec I) (R : Finset (Vec I)) :=
  R ∪ R.image (times C A)

lemma size (C : Machine I d) (A : Vec I) (R : Finset (Vec I)) :
    (put C A R).card≤ 2*R.card :=
  (card_union_le _ _).trans (by rw [two_mul];exact Nat.add_le_add_left card_image_le _)

lemma Displays.put {C : Machine I d} {A : Vec I} {S : Finset (Vec I)} {t : Vec I → ℚ}
    {n p : ℕ} (s : Displays t S n) (w : p.Prime)
    (h : ∀ v∈S,t (times C A v)=p*t v) : Displays t (SigmaFinch.put C A S) (p*n) := by
  constructor
  · intro v e
    rcases mem_union.mp e with e|e
    · obtain ⟨d,a,b⟩ := s.1 _ e
      exact ⟨d,dvd_mul_of_dvd_right a _,b⟩
    obtain ⟨y,g,rfl⟩ := mem_image.mp e
    obtain ⟨d,a,b⟩ := s.1 _ g
    exact ⟨p*d,mul_dvd_mul_left _ a,by rw [h _ g,b,Nat.cast_mul]⟩
  intro d a
  by_cases b : p∣d
  · obtain ⟨m,rfl⟩ := b
    obtain ⟨y,g,z⟩ := s.2 m (Nat.dvd_of_mul_dvd_mul_left w.pos a)
    exact ⟨_,mem_union_right _ (mem_image_of_mem _ g),by rw [h _ g,z,Nat.cast_mul]⟩
  obtain ⟨y,g,z⟩ := s.2 d ((w.coprime_iff_not_dvd.mpr b).symm.dvd_of_dvd_mul_left a)
  exact ⟨_,mem_union_left _ g,z⟩

#print axioms size
#print axioms Displays.put
end
end SigmaFinch

/-! Track the natural divisors represented by a finite list of coefficient vectors. -/

namespace SigmaFinch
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

structure Packet (_l : Tendsto V u atTop) (Z : I → U u) (R : ℕ → Finset (Vec I))
    (a : ℕ → ℕ) (c : ℕ) : Prop where
  listed : Small u V plain R
  card : ∀ᶠ i in u,(R i).card≤ c
  holds : ∀ᶠ i in u,Displays (read Z i) (R i) (a i)

lemma Packet.select (t : Packet l Z R a c)
    (y : ∀ᶠ i in u,B i∈R i) : ∃ b,Reads l Z B b ∧ ∀ᶠ i in u,b i∣a i := by
  have s := SigmaFinch.select l t.listed t.card y
  have e := (t.holds.and y).mono fun i h => h.1.1 (B i) h.2
  choose! b v r using fun i (a₀ : ∃ d : ℕ,d∣a i ∧ read Z i (B i)=d) => a₀
  exact ⟨b,⟨s,SigmaHeron.read_iff.mpr (e.mono r)⟩,e.mono v⟩

lemma seed (h : Plan l x p T k m Z C) :
    Packet l Z (fun i => {(C i).one}) (fun _ => 1) 1 := by
  refine ⟨h.setup.listed.map (fun c => ({c.one} : Finset (Vec I))),.of_forall fun _ => by simp,?_⟩
  filter_upwards [SigmaPin.one h.setup.one] with i w
  constructor
  · intro v e
    rw [mem_singleton.mp e]
    exact ⟨1,dvd_refl _,by simpa only [Nat.cast_one] using w⟩
  intro b e
  rw [Nat.eq_one_of_dvd_one e]
  exact ⟨_,mem_singleton_self _,by simpa only [Nat.cast_one] using w⟩

#print axioms Packet.select
#print axioms seed
end
end SigmaFinch

/-! Multiply every listed divisor by the next prime and retain all distinct rows. -/

namespace SigmaFinch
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

lemma Packet.extend (t : Packet l Z R a c) (h : Plan l x p T k m Z C)
    (s : N u (current x p j.val)∈span l Z) (w : Reads l Z A q)
    (g : ∀ᶠ i in u,(q i).Prime) (d : ∀ᶠ i in u,q i*a i∣current x p j.val i) :
    Packet l Z (fun i => put (C i) (A i) (R i)) (fun i => q i*a i) (2*c) := by
  have v : ∀ᶠ i in u,∀ e∈R i,
      read Z i (times (C i) (A i) e)=q i*read Z i e := by
    apply every l t.listed t.card
    intro B _ y
    obtain ⟨b,o,k⟩ := t.select y
    have r := h.frame.divisor j s (M:=fun i => q i*b i)
      ((k.and d).mono fun _ z => (mul_dvd_mul_left _ z.1).trans z.2)
    filter_upwards [correct h w o r,o.atPoint] with i e f
    rw [e,Nat.cast_mul]
    exact congrArg ((q i:ℚ)*·) f.symm
  exact ⟨(h.setup.listed.pair (w.1.pair t.listed)).map (fun z => put z.1 z.2.1 z.2.2),
    t.card.mono fun _ y => (size _ _ _).trans (Nat.mul_le_mul_left _ y),
    (t.holds.and (g.and v)).mono fun _ w => w.1.put w.2.1 w.2.2⟩

lemma Packet.transfer (t : Packet l Z R a c) (e : ∀ᶠ i in u,a i=b i) :
    Packet l Z R b c :=
  ⟨t.listed,t.card,(t.holds.and e).mono fun _ h => h.2 ▸ h.1⟩

#print axioms Packet.extend
#print axioms Packet.transfer
end
end SigmaFinch

/-! A single deterministic enumeration covers single, fourth-power and two-prime square parts. -/

namespace SigmaFinch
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

def twice (C : Machine I d) (A : Vec I) (R : Finset (Vec I)) :=
  put C A (put C A R)

lemma Packet.square (t : Packet l Z R a c) (h : Plan l x p T k m Z C)
    (s : N u (current x p j.val)∈span l Z) (w : Reads l Z A q)
    (g : ∀ᶠ i in u,(q i).Prime) (d : ∀ᶠ i in u,a i*q i^2∣current x p j.val i) :
    Packet l Z (fun i => twice (C i) (A i) (R i)) (fun i => a i*q i^2) (2*(2*c)) := by
  have y := d.mono fun i t => (show q i*(q i*a i)∣current x p j.val i by
    rwa [show q i*(q i*a i)=a i*q i^2 by ring])
  exact ((t.extend h s w g (y.mono fun _ e => (dvd_mul_left _ _).trans e)).extend h s w g y).transfer
    (.of_forall fun i => by ring)

def single (C : Machine I d) (B : Duo I) :=
  put C B.1 {C.one}

def supply (C : Machine I d) (e f : Duo I) :=
  if e=f then single C f else twice C f.2 (single C f)

def rows (C : Machine I d) (e f : Duo I) :=
  twice C e.2 (supply C e f)

lemma unit (C : Machine I d) (e f : Duo I) : C.one∈rows C e f := by
  have k (A : Vec I) (R : Finset (Vec I)) (s : C.one∈R) : C.one∈twice C A R :=
    mem_union_left _ (mem_union_left _ s)
  apply k
  have t : C.one∈single C f := mem_union_left _ (mem_singleton_self _)
  unfold supply
  split
  · exact t
  exact k _ _ t

#print axioms Packet.square
#print axioms unit
end
end SigmaFinch

/-! A repeated coefficient pair is equivalent to a lone square factor. -/

namespace SigmaFinch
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

lemma tag {L n b q a r : ℕ} (w : Layout L n b q a r) :
    a∣b ∧ (b=a → q=r) ∧ (b≠a → b=a*r^2) := by
  rcases w.shape with v|v
  · rw [v.1]
    exact ⟨dvd_refl _,fun _ => v.2,fun h => (h rfl).elim⟩
  have t : a< b := by
    rw [v]
    exact lt_mul_of_one_lt_right w.base.pos
      (w.two.1.one_lt.trans_le (Nat.le_self_pow (by decide) r))
  exact ⟨by rw [v];exact dvd_mul_right _ _,fun e => (t.ne e.symm).elim,fun _ => v⟩

lemma tags (t : Picked l m Z C D n e f b q a r) (h : Plan l x p T k m Z C) :
    ∀ᶠ i in u,e i=f i ↔ b i=a i := by
  filter_upwards [t.layout,t.left.1.atPoint,t.left.2.atPoint,t.right.1.atPoint,t.right.2.atPoint,
    listed_eq h.frame.free t.left.1.1 t.right.1.1,
    listed_eq h.frame.free t.left.2.1 t.right.2.1] with i z u v w y g d
  constructor
  · intro a₀
    rw [a₀,w] at u
    exact_mod_cast u.symm
  intro s
  exact Prod.ext (g (u.trans ((congrArg Nat.cast s).trans w.symm)))
    (d (v.trans ((congrArg Nat.cast ((tag z).2.1 s)).trans y.symm)))

lemma Packet.congr (t : Packet l Z R a c) (w : ∀ᶠ i in u,R i=S i)
    (y : c≤ h) : Packet l Z S a h :=
  ⟨t.listed.congr w,(t.card.and w).mono fun _ e => e.2 ▸ e.1.trans y,
    (t.holds.and w).mono fun _ e => e.2 ▸ e.1⟩

#print axioms tag
#print axioms tags
#print axioms Packet.congr
end
end SigmaFinch

/-! Summing exactly the distinct divisor vectors recovers the arithmetic divisor sum. -/

namespace SigmaFinch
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
open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

omit [Fintype I] in
lemma display_sum {t : Vec I → ℚ} {R : Finset (Vec I)} {n : ℕ}
    (w : Displays t R n) (h : Set.InjOn t R) (d : n≠0) :
    (∑ e∈R,t e)=(σ 1 n:ℚ) := by
  have q : R.image t=n.divisors.image (fun i : ℕ => (i:ℚ)) := by
    ext a
    constructor
    · intro y
      obtain ⟨v,b,rfl⟩ := mem_image.mp y
      obtain ⟨j,g,u⟩ := w.1 v b
      exact mem_image.mpr ⟨j,Nat.mem_divisors.mpr ⟨g,d⟩,u.symm⟩
    intro y
    obtain ⟨j,b,rfl⟩ := mem_image.mp y
    exact mem_image.mpr (w.2 j (Nat.mem_divisors.mp b).1)
  have j : Set.InjOn (fun i : ℕ => (i:ℚ)) n.divisors :=
    fun _ _ _ _ g => Nat.cast_injective (R:=ℚ) g
  calc
    _ = ∑ z∈R.image t,z := (sum_image (f:=id) h).symm
    _ = ∑ z∈n.divisors.image (fun i : ℕ => (i:ℚ)),z := by rw [q]
    _ = ∑ z∈n.divisors,(z:ℚ) := sum_image (f:=id) j
    _ = _ := by rw [sigma_one_apply,Nat.cast_sum]

def next (C : Machine I d) (e f : Duo I) :=
  ∑ v∈(rows C e f).erase C.one,v

lemma add_all (X : Vec I) (R : Finset (Vec I)) :
    form (∑ v∈R,v) X=∑ v∈R,form v X := by
  simp only [form,Finset.sum_apply,sum_mul]
  rw [sum_comm]

lemma next_value {C : Machine I d} {e f : Duo I} {X : Vec I} {n y : ℕ}
    (w : Displays (fun t => form t X) (rows C e f) n)
    (h : Set.InjOn (fun t => form t X) (rows C e f))
    (o : form C.one X=1) (d : n≠0) (b : y+1=σ 1 n) : form (next C e f) X=y := by
  have a := display_sum w h d
  rw [←b,Nat.cast_add,Nat.cast_one,←sum_erase_add _ _ (unit C e f),o] at a
  rw [next,add_all]
  exact add_right_cancel a

#print axioms display_sum
#print axioms add_all
#print axioms next_value
end
end SigmaFinch

/-! Each two-slot observation determines all the distinct divisors. -/

namespace SigmaFinch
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

lemma supplied (h : Plan l x p T k m Z C)
    (s : N u (current x p j.val)∈span l Z)
    (v : Picked l m Z C D (current x p j.val) e f b q a r) :
    Packet l Z (fun i => supply (C i) (e i) (f i)) b 8 := by
  have d : ∀ᶠ i in u,b i∣current x p j.val i := v.layout.mono fun _ w =>
    by rw [w.state];exact dvd_mul_right _ _
  have u₀ : Packet l Z (fun i => single (C i) (f i)) a 2 := by
    have g := (seed h).extend h s v.right.1 (v.layout.mono fun _ t => t.base)
      (by
        filter_upwards [v.layout,d] with i t w
        rw [mul_one]
        exact (tag t).1.trans w)
    exact g.transfer (.of_forall fun _ => mul_one _)
  by_cases y : ∀ᶠ i in u,b i=a i
  · apply (u₀.transfer (b:=b) (y.mono fun _ e => e.symm)).congr _ (by decide)
    filter_upwards [y,tags v h] with i a t
    rw [supply,ite_eq_left (t.mpr a)]
  have t := Ultrafilter.eventually_not.mpr y
  have z := (v.layout.and t).mono fun _ w => (tag w.1).2.2 w.2
  have w := u₀.square h s v.right.2 (v.layout.mono fun _ w => w.two.1)
    ((z.and d).mono fun _ w => w.1 ▸ w.2)
  apply (w.transfer (b:=b) (z.mono fun _ e => e.symm)).congr _ le_rfl
  filter_upwards [t,tags v h] with i a b
  rw [supply,ite_eq_right (mt b.mp a)]

lemma complete (h : Plan l x p T k m Z C)
    (s : N u (current x p j.val)∈span l Z)
    (v : Picked l m Z C D (current x p j.val) e f b q a r) :
    Packet l Z (fun i => rows (C i) (e i) (f i)) (current x p j.val) 32 := by
  have g := v.layout.mono fun _ y => y.state.symm
  exact ((supplied h s v).square h s v.left.2 (v.layout.mono fun _ y => y.one.1)
    (g.mono fun _ e => dvd_of_eq e)).transfer g

#print axioms supplied
#print axioms complete
end
end SigmaFinch

/-! Recover complementary divisor rows and certify every factorization by a cubic relation. -/

namespace SigmaFinch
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

lemma Packet.find (t : Packet l Z R n c) (d : ∀ᶠ i in u,a i∣n i) :
    ∃ A,Reads l Z A a ∧ ∀ᶠ i in u,A i∈R i := by
  have s := (t.holds.and d).mono fun i e => e.1.2 (a i) e.2
  choose! A g w using fun i (e : ∃ v∈R i,read Z i v=a i) => e
  exact ⟨A,⟨SigmaFinch.select l t.listed t.card (s.mono g),SigmaHeron.read_iff.mpr (s.mono w)⟩,s.mono g⟩

def Complements (C : Machine I d) (A : Vec I) (R : Finset (Vec I)) :=
  ∀ v∈R,∃ w∈R,ProdOK C A v w

lemma Packet.pairs (t : Packet l Z R n c) (h : Plan l x p T k m Z C)
    (w : Reads l Z A n) : ∀ᶠ i in u,Complements (C i) (A i) (R i) := by
  unfold Complements
  apply every l t.listed t.card
  intro B _ y
  obtain ⟨b,o,d⟩ := t.select y
  choose! a g using fun i (e : b i∣n i) => (show ∃ k,n i=b i*k from e)
  have j := d.mono g
  obtain ⟨D,s,v⟩ := t.find (a:=a) (j.mono fun i e => by rw [e];exact dvd_mul_left _ _)
  have e : val Z B*val Z D=val Z A := by
    rw [o.2,s.2,w.2,←N_mul,N,N]
    exact mk_eq_mk.mpr (j.mono fun i t => congrArg (Nat.cast : ℕ → ℚ) t.symm)
  filter_upwards [v,(h.product w.1 o.1 s.1).mpr e] with i t r
  exact ⟨D i,t,r⟩

lemma Packet.contains (t : Packet l Z R n c) (h : Plan l x p T k m Z C)
    (w : Reads l Z A a) (d : ∀ᶠ i in u,a i∣n i) : ∀ᶠ i in u,A i∈R i := by
  obtain ⟨B,s,v⟩ := t.find d
  filter_upwards [SigmaHeron.vector_eq h.frame.free w.1 s.1 (w.2.trans s.2.symm),v] with i e z
  rwa [e]

#print axioms Packet.find
#print axioms Packet.pairs
#print axioms Packet.contains
end
end SigmaFinch
