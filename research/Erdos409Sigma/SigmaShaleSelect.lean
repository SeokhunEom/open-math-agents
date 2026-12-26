import SigmaShaleTrial

/-! The default policy agrees with the two-slot policy when fewer than
three square factors occur, and repeats the last actual slot. -/

namespace SigmaShale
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

variable {n P U₀ s R : ℕ → ℕ}
open SigmaRobin (Two Witness Side)

abbrev guess (m : ℕ) (V : ℕ → ℕ) (C : ℕ → Machine I d) (A : ℕ → Vec I) :=
  fun i => first (low m V i) (C i) (A i)

abbrev rest (m : ℕ) (V : ℕ → ℕ) (C : ℕ → Machine I d) (A : ℕ → Vec I) :=
  fun i => (guess m V C A i).1

lemma thrice (z : Three L c v) :
    Cut L c v (first L c v) ∧ Two L c (first L c v).1 := by
  rw [first,dite_eq_left z]
  exact z.choose_spec

lemma trials (h : Plan l x p T k m Z C) (t : Small u V plain A)
    (z : ∀ᶠ i in u,Three (low m V i) (C i) (A i)) :
    Trial u V m (field l T : Set (U u)) Z (guess m V C A) ∧
    Trial u V m (field l T : Set (U u)) Z (SigmaRobin.guess m V C (rest m V C A)) ∧
    Trial u V m (field l T : Set (U u)) Z (SigmaRobin.more m V C (rest m V C A)) ∧
    (state Z (guess m V C A)).1*(state Z (guess m V C A)).2^2=val Z A ∧
    (state Z (SigmaRobin.guess m V C (rest m V C A))).1*
        (state Z (SigmaRobin.guess m V C (rest m V C A))).2^2=(state Z (guess m V C A)).1 ∧
    (state Z (SigmaRobin.more m V C (rest m V C A))).1*
        (state Z (SigmaRobin.more m V C (rest m V C A))).2^2=
          (state Z (SigmaRobin.guess m V C (rest m V C A))).1 := by
  have y : Small u V plain (guess m V C A) :=
    ((SigmaHeron.listed u V m).pair (h.setup.listed.pair t)).map fun z => first z.1 z.2.1 z.2.2
  obtain ⟨a,b⟩ := h.trial t y (z.mono fun _ f => (thrice f).1)
  obtain ⟨q,r,j,i⟩ := SigmaRobin.trials h (y.map Prod.fst) (z.mono fun _ f => (thrice f).2)
  exact ⟨a,q,r,b,j,i⟩

lemma shorter (h : Plan l x p T k m Z C) (v : Reads l Z A n)
    (w : SigmaRobin.Aligned l m Z C A n) : Aligned l m Z C A n := by
  obtain ⟨e,f,b,q,a,r,z⟩ := w
  have p : ∀ᶠ i in u,¬Three (low m V i) (C i) (A i) := by
    apply Ultrafilter.eventually_not.mpr
    intro c
    obtain ⟨x,y,t,j,k,i⟩ := trials h v.1 c
    rcases Ultrafilter.eventually_or.mp (z.layout.mono fun _ p => p.shape) with u₁|u₂
    · have d := SigmaRobin.square (a:=a) (q:=q) v
        ((z.layout.and u₁).mono fun _ e => by rw [e.1.state,e.2.1])
      exact x.one y (j.trans d) k h.size l (z.layout.mono fun _ p => ⟨p.base,p.one.1⟩)
    have d := SigmaRobin.square (a:=a) (q:=fun i => q i*r i) v
      ((z.layout.and u₂).mono fun _ e => by rw [e.1.state,e.2];ring)
    exact trial_two x y t (j.trans d) k i h.size (q:=q) (r:=r)
      (z.layout.mono fun _ p => ⟨p.base,p.one.1,p.two.1⟩)
  refine ⟨e,f,f,b,q,a,r,a,r,z.left,z.right,z.right,?_,?_⟩
  · filter_upwards [z.layout] with i t
    exact ⟨t.base,t.large,⟨t.one.1,t.one.2.1⟩,⟨t.two.1,t.two.2.1⟩,
      ⟨t.two.1,t.two.2.1⟩,t.state,t.shape,.inl ⟨rfl,rfl⟩,t.coprime.1,t.coprime.2,t.coprime.2⟩
  filter_upwards [z.fits,p] with i t y
  rw [Fits,first,dite_eq_right y,second,ite_eq_right y,third,ite_eq_right y]
  exact ⟨t.1,t.2,_,Ratio.refl _ _⟩

#print axioms guess
#print axioms rest
#print axioms thrice
#print axioms trials
#print axioms shorter

end
end SigmaShale

