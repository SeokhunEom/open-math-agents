import SigmaCubicDensityAll

/-! Families of short chains. Only pairwise distinctness in each of the first four columns is required. -/

namespace SigmaCubicFamily
noncomputable section
open Filter Finset
open scoped Classical
open SigmaFrameSample (Row Visit)
open SigmaDense (level pull support unique_chain)
open SigmaTripleDensity (Mark Limit uniform)
open SigmaSieve (Chain)
open SigmaCubicDensity (visit box)

variable {u : Ultrafilter ℕ} {C k m n i j : ℕ}
variable {a q : ℕ → ℕ → ℕ} {S : Finset ℕ}
variable {Q A : ℕ → ℕ → ℕ → ℕ} {T : ℕ → Finset ℕ}

structure Family (C m : ℕ) (S : Finset ℕ) (a q : ℕ → ℕ → ℕ) : Prop where
  chain : ∀ i∈S,Chain m 6 (a i) (q i)
  upper : ∀ i∈S,∀ j≤5,q i j≤ C*m ∧ a i j≤ C*m
  inj : ∀ j≤3,Set.InjOn (fun i => (q i j,a i j)) (S : Set ℕ)

abbrev col (Q : ℕ → ℕ → ℕ → ℕ) (j : ℕ) := pull (fun m i => Q m i j)

lemma sample (d : SigmaDense.Full u level) (s : support T∈u) (p : 0< C)
    (h : ∀ m,Family C m (T m) (A m) (Q m)) (z : j≤3) :
    Row u (fun _ => C) level (col Q j) (col A j) (col Q (j+1)) (col A (j+1))
      (col Q (j+2)) (col A (j+2)) (col Q (j+3)) (col A (j+3)) := by
  have f : ∀ᶠ i in u,i∈support T := s
  have e : SigmaDense.Unique T (fun m i => Q m i j) (fun m i => A m i j) :=
    fun m => (h m).inj _ z
  have g (m i) (hi : i∈T m) := visit ((h m).chain _ hi) (C:=C) (i:=0)
    ⟨by decide,fun d hd => by simpa using (h m).upper _ hi d hd⟩ z
  constructor
  · filter_upwards [f] with i hi
    simpa only [Nat.zero_add,level,col,pull] using g _ _ hi
  apply d.both p _ (e.at s)
  filter_upwards [f] with i hi
  have y := g _ _ hi
  rw [Nat.zero_add] at y
  exact ⟨y.t.e.src.qp,y.t.hq,y.t.e.src.ap,y.t.ha⟩

#print axioms sample
end
end SigmaCubicFamily

/-! The sublinear estimate is uniform in the number of separate chains and in their labels. -/

namespace SigmaCubicFamily
noncomputable section
open Filter Finset
open scoped Classical
open SigmaFrameSample (Row Visit)
open SigmaDense (level pull support unique_chain)
open SigmaTripleDensity (Mark Limit uniform)
open SigmaSieve (Chain)
open SigmaCubicDensity (visit box)

variable {u : Ultrafilter ℕ} {C k m n i j : ℕ}
variable {a q : ℕ → ℕ → ℕ} {S : Finset ℕ}
variable {Q A : ℕ → ℕ → ℕ → ℕ} {T : ℕ → Finset ℕ}

lemma sparse (p : 0< C) (k : ℕ) (h : ∀ m, Family C m (T m) (A m) (Q m)) :
    ∀ᶠ m in atTop,k*(T m).card< m := by
  by_contra y
  have g : ∃ᶠ m in atTop,m≤ k*(T m).card := by
    simpa only [Filter.Frequently,not_le] using y
  obtain ⟨u,s,l,d⟩ := SigmaDense.at_positions g
  exact SigmaFrameSample.impossible l (SigmaEnvelope.constant p)
    (sample d s p h (j:=0) (by decide)) (sample d s p h (j:=1) (by decide))
    (sample d s p h (j:=2) (by decide)) (sample d s p h (j:=3) (by decide))

def Bound (C k m : ℕ) :=
  ∀ (S : Finset ℕ) (a q : ℕ → ℕ → ℕ), Family C m S a q → k*S.card< m

theorem count (p : 0< C) (k : ℕ) : ∃ M,∀ m≥ M,Bound C k m := by
  have v (m : ℕ) : ∃ (S : Finset ℕ) (a q : ℕ → ℕ → ℕ),
      Family C m S a q ∧ (k*S.card< m → Bound C k m) := by
    by_cases e : Bound C k m
    · exact ⟨∅,0,0,⟨by simp,by simp,by simp⟩,fun _ => e⟩
    unfold Bound at e
    push Not at e
    obtain ⟨S,a,q,h,n⟩ := e
    exact ⟨S,a,q,h,fun j => (j.not_ge n).elim⟩
  choose T A Q h g using v
  exact eventually_atTop.1 ((sparse p k h).mono fun m => g m)

#print axioms sparse
#print axioms count
end
end SigmaCubicFamily

/-! Strict increase supplies the required injectivity across disjoint or overlapping pieces of a single orbit. -/

namespace SigmaCubicFamily
noncomputable section
open Filter Finset
open scoped Classical
open SigmaFrameSample (Row Visit)
open SigmaDense (level pull support unique_chain)
open SigmaTripleDensity (Mark Limit uniform)
open SigmaSieve (Chain)
open SigmaCubicDensity (visit box)

variable {u : Ultrafilter ℕ} {C k m n i j : ℕ}
variable {a q : ℕ → ℕ → ℕ} {S : Finset ℕ}
variable {Q A : ℕ → ℕ → ℕ → ℕ} {T : ℕ → Finset ℕ}

theorem segment (h : Bound C k m) (p : 0< m) {x : ℕ → ℕ} (e : StrictMono x)
    {t : ℕ → ℕ} (d : Function.Injective t) (b : ∀ i∈S,x (t i+6)≤ C*m^3)
    (w : ∀ i∈S,∃ a q,Chain m 6 a q ∧ ∀ j≤6,x (t i+j)=a j*q j^2) :
    k*S.card< m := by
  choose! a q c f using w
  apply h S a q
  refine ⟨c,?_,?_⟩
  · intro i hi j hj
    apply box p (c i hi) (by omega)
    rw [←f i hi j (by omega)]
    exact (e.monotone (by omega : t i+j≤ t i+6)).trans (b i hi)
  intro j hj i hi v hv g
  have r := congrArg (fun z : ℕ × ℕ => z.2*z.1^2) g
  change a i j*q i j^2=a v j*q v j^2 at r
  rw [←f i hi j (by omega),←f v hv j (by omega)] at r
  exact d (Nat.add_right_cancel (e.injective r))

#print axioms segment
end
end SigmaCubicFamily
