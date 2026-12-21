import SigmaHeronPaper

/-! Select and align two slots for every admissible state. -/

/-! Give preference to two successive square divisors. Compute the second choice after receiving the exact first row. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}

variable [Fintype I]

def Has (L : ℕ) (c : Machine I d) (v : Vec I) := ∃ e,Cut L c v e
def Two (L : ℕ) (c : Machine I d) (v : Vec I) := ∃ e,Cut L c v e ∧ Has L c e.1

def take (L : ℕ) (c : Machine I d) (v : Vec I) :=
  if h : Has L c v then h.choose else 0

def first (L : ℕ) (c : Machine I d) (v : Vec I) :=
  if h : Two L c v then h.choose else take L c v

def second (L : ℕ) (c : Machine I d) (v : Vec I) (e : Duo I) :=
  if Two L c v then take L c e.1 else e

lemma take_ok (h : Has L c v) : Cut L c v (take L c v) := by
  rw [take,dite_eq_left h]
  exact h.choose_spec

lemma twice (h : Two L c v) :
    Cut L c v (first L c v) ∧ Cut L c (first L c v).1 (take L c (first L c v).1) := by
  rw [first,dite_eq_left h]
  exact ⟨h.choose_spec.1,take_ok h.choose_spec.2⟩

lemma once (h : Has L c v) : Cut L c v (first L c v) := by
  by_cases b : Two L c v
  · exact (twice b).1
  rw [first,dite_eq_right b]
  exact take_ok h

def Fits (L : ℕ) (c : Machine I d) (v : Vec I) (e f : Duo I) :=
  (∃ t,Ratio L e (first L c v) t) ∧ ∃ s,Ratio L f (second L c v e) s

#print axioms take_ok
#print axioms twice
#print axioms once
end
end SigmaRobin

/-! An actual prime and its cofactor witness the numerical tests for a proposed division. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}
variable [Fintype I]

structure Witness (l : Tendsto V u atTop) (m : ℕ) (Z : I → U u)
    (e : ℕ → Duo I) (a q : ℕ → ℕ) : Prop where
  actual : Actual l Z e a q
  cofactor : SigmaBox.Natural u V (N u a)
  root : SigmaBox.Natural u V (N u q)
  large : ∀ᶠ i in u,low m V i< q i
  prime : ∀ᶠ i in u,(q i).Prime

lemma Witness.test (w : Witness l m Z e a q) (h : Plan l x p T k m Z C)
    (s : Small u V plain A) (v : val Z A=N u a*N u q^2) :
    ∀ᶠ i in u,Cut (low m V i) (C i) (A i) (e i) := by
  have g := (h.square s w.actual.listed).mpr (w.actual.eval.trans v.symm)
  filter_upwards [(h.rows w.actual.1 w.cofactor).1,(h.rows w.actual.2 w.root).1,
    h.screen w.actual.2 w.root w.large,g] with i a b t r
  exact ⟨a,b,t,r⟩

lemma Witness.member (w : Witness l m Z e a q) (h : Plan l x p T k m Z C) :
    N u q∈field l T := h.frame.inside (h.descend w.actual.2 w.root)

lemma Witness.matches (w : Witness l m Z e a q) (h : Plan l x p T k m Z C)
    (s : Small u V plain A) (v : val Z A=N u a*N u q^2)
    (p : ∀ᶠ i in u,(a i).Prime) :
    ∀ᶠ i in u,∃ t,Ratio (low m V i) (e i) (take (low m V i) (C i) (A i)) t := by
  have g := (w.test h s v).mono fun i t => take_ok (show Has (low m V i) (C i) (A i) from ⟨e i,t⟩)
  have b := ((SigmaHeron.listed u V m).pair (h.setup.listed.pair s)).map
    (fun z => take z.1 z.2.1 z.2.2)
  obtain ⟨j,t⟩ := h.trial s b g
  exact j.matching h w.actual (w.member h) (t.trans v) w.prime
    (j.solitary (t.trans v) h.size l (p.and w.prime))

#print axioms Witness.test
#print axioms Witness.member
#print axioms Witness.matches
end
end SigmaRobin

/-! When only one square is present, the selector repeats the first pair in its second slot. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}
variable [Fintype I]

abbrev guess (m : ℕ) (V : ℕ → ℕ) (C : ℕ → Machine I d) (A : ℕ → Vec I) :=
  fun i => first (low m V i) (C i) (A i)

abbrev more (m : ℕ) (V : ℕ → ℕ) (C : ℕ → Machine I d) (A : ℕ → Vec I) :=
  fun i => take (low m V i) (C i) (guess m V C A i).1

lemma trials (h : Plan l x p T k m Z C) (s : Small u V plain A)
    (c : ∀ᶠ i in u,Two (low m V i) (C i) (A i)) :
    Trial u V m (field l T : Set (U u)) Z (guess m V C A) ∧
    Trial u V m (field l T : Set (U u)) Z (more m V C A) ∧
    (state Z (guess m V C A)).1*(state Z (guess m V C A)).2^2=val Z A ∧
    (state Z (more m V C A)).1*(state Z (more m V C A)).2^2=(state Z (guess m V C A)).1 := by
  have t := SigmaHeron.listed u V m
  have y : Small u V plain (guess m V C A) :=
    (t.pair (h.setup.listed.pair s)).map fun z => first z.1 z.2.1 z.2.2
  have z : Small u V plain (more m V C A) :=
    (t.pair (h.setup.listed.pair y)).map fun z => take z.1 z.2.1 z.2.2.1
  obtain ⟨a,b⟩ := h.trial s y (c.mono fun _ f => (twice f).1)
  obtain ⟨r,l⟩ := h.trial (y.map Prod.fst) z (c.mono fun _ f => (twice f).2)
  exact ⟨a,r,b,l⟩

lemma Witness.single (w : Witness l m Z e a q) (h : Plan l x p T k m Z C)
    (s : Small u V plain A) (v : val Z A=N u a*N u q^2)
    (p : ∀ᶠ i in u,(a i).Prime) :
    ∀ᶠ i in u,Fits (low m V i) (C i) (A i) (e i) (e i) := by
  have b : ∀ᶠ i in u,¬Two (low m V i) (C i) (A i) := by
    apply Ultrafilter.eventually_not.mpr
    intro q
    obtain ⟨a,r,x,y⟩ := trials h s q
    exact a.one r (x.trans v) y h.size l (p.and w.prime)
  filter_upwards [b,w.matches h s v p] with i y z
  exact ⟨by rwa [first,dite_eq_right y],by rw [second,ite_eq_right y];exact ⟨_,Ratio.refl _ _⟩⟩

#print axioms trials
#print axioms Witness.single
end
end SigmaRobin

/-! Test either ordering of two squares against the same selector. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}
variable [Fintype I]

structure Side (l : Tendsto V u atTop) (m : ℕ) (Z : I → U u)
    (e f : ℕ → Duo I) (a q r : ℕ → ℕ) : Prop where
  first : Witness l m Z e (fun i => a i*r i^2) q
  next : Witness l m Z f a r

lemma mul (a b : ℕ → ℕ) (u : Ultrafilter ℕ) :
    N u (fun i => a i*b i^2)=N u a*N u b^2 := by
  unfold N
  rw [←map_pow,←map_mul]
  simp only [Nat.cast_mul,Nat.cast_pow]
  rfl

lemma reorder (a q r : ℕ → ℕ) (u : Ultrafilter ℕ) :
    N u a*N u (fun i => q i*r i)^2=N u (fun i => a i*r i^2)*N u q^2 := by
  rw [mul,SigmaUltralog.N_mul]
  ring

lemma Side.two (w : Side l m Z e f a q r) (h : Plan l x p T k m Z C)
    (s : Small u V plain A) (v : val Z A=N u a*N u (fun i => q i*r i)^2) :
    ∀ᶠ i in u,Two (low m V i) (C i) (A i) := by
  have t := w.first.test h s (v.trans (reorder a q r u))
  have j := w.next.test h w.first.actual.1.1 (w.first.actual.1.2.trans (mul a r u))
  filter_upwards [t,j] with i b d
  exact ⟨e i,b,f i,d⟩

lemma Side.agree (w : Side l m Z e f a q r) (h : Plan l x p T k m Z C)
    (s : Small u V plain A) (v : val Z A=N u a*N u (fun i => q i*r i)^2)
    (b : ∀ᶠ i in u,(a i).Prime)
    (n : Narrow u (width m V) ((state Z (guess m V C A)).2/N u q)) :
    ∀ᶠ i in u,Fits (low m V i) (C i) (A i) (e i) (f i) := by
  have t := w.two h s v
  obtain ⟨i,_,j,_⟩ := trials h s t
  have g := i.matching h w.first.actual (w.first.member h)
    (j.trans (v.trans (reorder a q r u))) w.first.prime n
  have y := w.next.matches h w.first.actual.1.1 (w.first.actual.1.2.trans (mul a r u)) b
  filter_upwards [t,g,y] with i s u r
  exact ⟨u,by rwa [second,ite_eq_left s]⟩

#print axioms mul
#print axioms reorder
#print axioms Side.two
#print axioms Side.agree
end
end SigmaRobin

/-! The two-stage selector aligns with an ordering of the actual prime factors. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}
variable [Fintype I]

theorem orient {e' f' : ℕ → Duo I} (w : Side l m Z e f a q r)
    (w' : Side l m Z e' f' a r q) (h : Plan l x p T k m Z C)
    (s : Small u V plain A) (v : val Z A=N u a*N u (fun i => q i*r i)^2)
    (b : ∀ᶠ i in u,(a i).Prime) :
    (∀ᶠ i in u,Fits (low m V i) (C i) (A i) (e i) (f i)) ∨
    (∀ᶠ i in u,Fits (low m V i) (C i) (A i) (e' i) (f' i)) := by
  obtain ⟨g,d,t,j⟩ := trials h s (w.two h s v)
  rcases g.two d (t.trans v) j h.size l (b.and (w.first.prime.and w.next.prime)) with i|i
  · exact .inl (w.agree h s v b i)
  have y : val Z A=N u a*N u (fun i => r i*q i)^2 := by
    rw [v,SigmaUltralog.N_mul,SigmaUltralog.N_mul,mul_comm (N u q)]
  exact .inr (w'.agree h s y b i)

lemma witness (h : Plan l x p T k m Z C)
    (s : N u (current x p j.val)∈span l Z)
    (t : ∀ᶠ i in u,(q i).Prime ∧ low m V i< q i ∧ a i∣current x p j.val i ∧
      q i∣current x p j.val i) : ∃ e,Witness l m Z e a q := by
  have da := t.mono fun _ h => h.2.2.1
  have dq := t.mono fun _ h => h.2.2.2
  obtain ⟨A,r⟩ := SigmaHeron.offer (h.frame.divisor j s da)
  obtain ⟨Q,o⟩ := SigmaHeron.offer (h.frame.divisor j s dq)
  exact ⟨fun i => (A i,Q i),⟨r,o⟩,h.frame.src.size j _ (.inr ⟨a,rfl,da⟩),
    h.frame.src.size j _ (.inr ⟨q,rfl,dq⟩),t.mono fun _ h => h.2.1,t.mono fun _ h => h.1⟩

#print axioms orient
#print axioms witness
end
end SigmaRobin

/-! The two-slot representation of a state includes a repeated slot for the single-root case. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}
variable [Fintype I]
open SigmaHeavy (Rough Simple Balanced)
open SigmaSail (Shape)
variable {n P U₀ : ℕ → ℕ}

def Root (L q : ℕ) := q.Prime ∧ L< q ∧ q%3=2

structure Layout (L n b q a r : ℕ) : Prop where
  base : a.Prime
  large : L< a
  one : Root L q
  two : Root L r
  state : n=b*q^2
  shape : (b=a ∧ q=r) ∨ b=a*r^2
  coprime : a≠q ∧ a≠r

def Lone (L n a q : ℕ) := a.Prime ∧ L< a ∧ Root L q ∧ n=a*q^2 ∧ a≠q
def Both (L n a q r : ℕ) := a.Prime ∧ L< a ∧ Root L q ∧ Root L r ∧ n=a*(q*r)^2 ∧ a≠q ∧ a≠r

lemma shape {L n H B : ℕ} (s : Shape H B n) (d : L≤ H) :
    (∃ a q,Lone L n a q) ∨ ∃ a q r,Both L n a q r := by
  rcases s with ⟨rough,h|h⟩
  · obtain ⟨a,q,p,u,pa,f,g⟩ := h
    have b := rough a p.one_lt (by rw [g]; exact dvd_mul_right _ _)
    have r := rough q u.one_lt (by rw [g]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)
    exact .inl ⟨a,q,p,d.trans_lt b,⟨u,d.trans_lt r,f⟩,g,pa⟩
  obtain ⟨a,q,r,p,u,v,pa,pb,_,j,t,a₀,_,q₀,_,r₀,_,g⟩ := h
  exact .inr ⟨a,q,r,p,d.trans_lt a₀,⟨u,d.trans_lt q₀,j⟩,⟨v,d.trans_lt r₀,t⟩,g,pa,pb⟩

lemma Both.swap {L n a q r : ℕ} (s : Both L n a q r) : Both L n a r q :=
  ⟨s.1,s.2.1,s.2.2.2.1,s.2.2.1,by rw [mul_comm r];exact s.2.2.2.2.1,s.2.2.2.2.2.symm⟩

lemma Both.eq {L n a q r : ℕ} (s : Both L n a q r) : n=a*r^2*q^2 := by
  rw [s.2.2.2.2.1]
  ring

lemma Both.layout {L n a q r : ℕ} (s : Both L n a q r) : Layout L n (a*r^2) q a r :=
  ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.eq,.inr rfl,s.2.2.2.2.2⟩

#print axioms shape
#print axioms Both.swap
#print axioms Both.eq
#print axioms Both.layout
end
end SigmaRobin

/-! A single square prime gives an aligned pair of identical slots. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}
variable [Fintype I]
open SigmaHeavy (Rough Simple Balanced)
open SigmaSail (Shape)
variable {n P U₀ : ℕ → ℕ}

structure Picked (l : Tendsto V u atTop) (m : ℕ) (Z : I → U u) (C : ℕ → Machine I d)
    (A : ℕ → Vec I) (n : ℕ → ℕ) (e f : ℕ → Duo I) (b q a r : ℕ → ℕ) : Prop where
  left : Actual l Z e b q
  right : Actual l Z f a r
  layout : ∀ᶠ i in u,Layout (low m V i) (n i) (b i) (q i) (a i) (r i)
  fits : ∀ᶠ i in u,Fits (low m V i) (C i) (A i) (e i) (f i)

def Aligned (l : Tendsto V u atTop) (m : ℕ) (Z : I → U u) (C : ℕ → Machine I d)
    (A : ℕ → Vec I) (n : ℕ → ℕ) := ∃ e f b q a r,Picked l m Z C A n e f b q a r

lemma square (w : Reads l Z A n) (v : ∀ᶠ i in u,n i=a i*q i^2) :
    val Z A=N u a*N u q^2 := by
  rw [w.2,←mul,N,N]
  exact mk_eq_mk.mpr (v.mono fun i h => congrArg (Nat.cast : ℕ → ℚ) h)

lemma lone (h : Plan l x p T k m Z C)
    (s : N u (current x p j.val)∈span l Z) (y : Reads l Z A (current x p j.val))
    (w : ∀ᶠ i in u,Lone (low m V i) (current x p j.val i) (a i) (q i)) :
    Aligned l m Z C A (current x p j.val) := by
  have z := w.mono fun _ v => v.2.2.2.1
  obtain ⟨e,r⟩ := witness h s (a:=a) (q:=q) (by
    filter_upwards [w,z] with i g t
    rw [t]
    exact ⟨g.2.2.1.1,g.2.2.1.2.1,dvd_mul_right _ _,
      dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _⟩)
  refine ⟨e,e,a,q,a,q,r.actual,r.actual,?_,
    r.single h y.1 (square y z) (w.mono fun _ g => g.1)⟩
  filter_upwards [w] with i g
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.1,g.2.2.2.1,.inl ⟨rfl,rfl⟩,
    g.2.2.2.2,g.2.2.2.2⟩

#print axioms square
#print axioms lone
end
end SigmaRobin

/-! Align both slots, allowing a repeated fourth-power prime. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}
variable [Fintype I]
open SigmaHeavy (Rough Simple Balanced)
open SigmaSail (Shape)
variable {n P U₀ : ℕ → ℕ}

lemma side (h : Plan l x p T k m Z C)
    (s : N u (current x p j.val)∈span l Z)
    (w : ∀ᶠ i in u,Both (low m V i) (current x p j.val i) (a i) (q i) (r i)) :
    ∃ e f,Side l m Z e f a q r := by
  obtain ⟨e,t⟩ := witness h s (a:=fun i => a i*r i^2) (q:=q) (by
    filter_upwards [w] with i g
    rw [g.eq]
    exact ⟨g.2.2.1.1,g.2.2.1.2.1,dvd_mul_right _ _,
      dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _⟩)
  obtain ⟨f,y⟩ := witness h s (a:=a) (q:=r) (by
    filter_upwards [w] with i g
    rw [g.eq]
    exact ⟨g.2.2.2.1.1,g.2.2.2.1.2.1,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _) _⟩)
  exact ⟨e,f,t,y⟩

lemma both (h : Plan l x p T k m Z C)
    (s : N u (current x p j.val)∈span l Z) (y : Reads l Z A (current x p j.val))
    (w : ∀ᶠ i in u,Both (low m V i) (current x p j.val i) (a i) (q i) (r i)) :
    Aligned l m Z C A (current x p j.val) := by
  obtain ⟨e,f,t⟩ := side h s w
  have g := w.mono fun _ v => v.swap
  obtain ⟨e',f',t'⟩ := side h s g
  have z := square (a:=a) (q:=fun i => q i*r i) y (w.mono fun _ v => v.2.2.2.2.1)
  rcases orient t t' h y.1 z (w.mono fun _ v => v.1) with b|b
  · exact ⟨e,f,_,q,a,r,t.first.actual,t.next.actual,w.mono fun _ v => v.layout,b⟩
  exact ⟨e',f',_,r,a,q,t'.first.actual,t'.next.actual,g.mono fun _ v => v.layout,b⟩

#print axioms side
#print axioms both
end
end SigmaRobin

/-! The shifted shape hypotheses hold on the same squared level as the linear frame. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}
variable [Fintype I]
open SigmaHeavy (Rough Simple Balanced)
open SigmaSail (Shape)
variable {n P U₀ : ℕ → ℕ}
open SigmaRoute (power)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample)

structure Window (u : Ultrafilter ℕ) (V x p : ℕ → ℕ) (m : ℕ) : Prop where
  chain : Chain x
  high : ∀ j : Offset u V,SigmaBox.Natural u V (N u (current x p j.val))
  rows : ∀ j : Offset u V,∀ᶠ i in u,∃ h b,low m V i≤ h ∧ Shape h b (current x p j.val i)

theorem window (s : Sample u x V H K p) (d : 16≤ m) :
    Window u (power 2 V) x p m := by
  have a : 0<2 := by decide
  refine ⟨s.chain,?_,?_⟩
  · intro j
    refine ⟨current x p j.val,?_,rfl⟩
    have z := SigmaDahlia.size s ⟨j.val,(SigmaRoute.short a).mp j.property⟩
    filter_upwards [z,s.top.eventually (eventually_ge_atTop 1)] with i t b
    change current x p j.val i≤(V i^2)^5
    rw [←pow_mul]
    exact t.2.1.trans (Nat.pow_le_pow_right b (by decide))
  intro j
  obtain ⟨A,B,v,y⟩ := SigmaIris.scale s ((SigmaRoute.short a).mp j.property)
  filter_upwards [v.window,y] with i t b
  refine ⟨_,_,?_,t.source (j.val i) (by omega)⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 8≠0)).mp
  apply (SigmaHeron.upper d (power 2 V) i).trans
  change V i^2≤(A i^B i)^8
  apply (Nat.pow_le_pow_left t.wide 2).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by have := t.large;exact pow_pos (by omega) _) (by decide)

#print axioms window
end
end SigmaRobin

/-! At every short shift with a listed input row, the two slots can be filled by actual observations. -/

namespace SigmaRobin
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
open SigmaHeron (Plan Trial Cut Actual Reads val low)
open SigmaIndex (Ratio)
variable {L : ℕ} {c : Machine I d} {v : Vec I} {E F : Duo I}
variable {b : ℕ → ℕ}
variable [Fintype I]
open SigmaHeavy (Rough Simple Balanced)
open SigmaSail (Shape)
variable {n P U₀ : ℕ → ℕ}
open SigmaRoute (power)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample)

theorem align (w : Window u V x p m) (h : Plan l x p T k m Z C)
    (j : Offset u V) (y : Reads l Z A (current x p j.val)) :
    Aligned l m Z C A (current x p j.val) := by
  have s := h.descend y (w.high j)
  let n := current x p j.val
  have d : ∀ᶠ i in u,(∃ a q,Lone (low m V i) (n i) a q) ∨
      ∃ a q r,Both (low m V i) (n i) a q r := by
    filter_upwards [w.rows j] with i e
    obtain ⟨_,_,t,g⟩ := e
    exact shape g t
  rcases Ultrafilter.eventually_or.mp d with a₀|b
  · choose! a q t using fun i (g : ∃ a q,Lone (low m V i) (n i) a q) => g
    exact lone h s y (a:=a) (q:=q) (a₀.mono t)
  choose! a q r t using fun i (g : ∃ a q r,Both (low m V i) (n i) a q r) => g
  exact both h s y (a:=a) (q:=q) (r:=r) (b.mono t)

#print axioms align
end
end SigmaRobin
