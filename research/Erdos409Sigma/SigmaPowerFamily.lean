import SigmaSparseVisit

/-! Six transitions suffice for a sublinear count with an arbitrary subpower multiplier on the coordinates. -/

namespace SigmaPowerFamily
noncomputable section
open Filter Finset
open scoped Classical
open SigmaDense (level pull support)
open SigmaCubicDensity (visit box)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {B : ℕ → ℕ} {k m j C : ℕ} {S : Finset ℕ}
variable {Q A : ℕ → ℕ → ℕ → ℕ} {T : ℕ → Finset ℕ}

structure Family (C m : ℕ) (S : Finset ℕ) (a q : ℕ → ℕ → ℕ) : Prop where
  chain : ∀ i∈S,Chain m 6 (a i) (q i)
  upper : ∀ i∈S,∀ j≤5,q i j≤ C*m ∧ a i j≤ C*m
  inj : ∀ j≤4,Set.InjOn (fun i => (q i j,a i j)) (S : Set ℕ)

abbrev col (Q : ℕ → ℕ → ℕ → ℕ) (j : ℕ) := pull (fun m i => Q m i j)

lemma sample (l : Tendsto level u atTop) (d : SigmaDense.Full u level) (s : support T∈u) (p : SigmaEnvelope.Cap B)
    (h : ∀ m,Family (B m) m (T m) (A m) (Q m)) (z : j≤3) :
    SigmaCross.Row u B level (col Q j) (col A j) (col Q (j+1)) (col A (j+1))
      (col Q (j+2)) (col A (j+2)) (col Q (j+3)) (col A (j+3)) := by
  have f : ∀ᶠ i in u,i∈support T := s
  have e : SigmaDense.Unique T (fun m i => Q m i j) (fun m i => A m i j) :=
    fun m => (h m).inj _ (by omega)
  have g (m i) (hi : i∈T m) := visit ((h m).chain _ hi) (C:=B m) (i:=0)
    ⟨by decide,fun d hd => by simpa using (h m).upper _ hi d hd⟩ z
  have t : SigmaDense.Unique T (fun m i => Q m i (j+1)) (fun m i => A m i (j+1)) :=
    fun m => (h m).inj _ (by omega)
  apply SigmaLabels.cross l p d (e.at s) (t.at s)
  filter_upwards [f] with i hi
  simpa only [Nat.zero_add,level,col,pull] using g _ _ hi

lemma sparse (p : SigmaEnvelope.Cap B) (k : ℕ) (h : ∀ m, Family (B m) m (T m) (A m) (Q m)) :
    ∀ᶠ m in atTop,k*(T m).card< m := by
  by_contra y
  have g : ∃ᶠ m in atTop,m≤ k*(T m).card := by
    simpa only [Filter.Frequently,not_le] using y
  obtain ⟨u,s,l,d⟩ := SigmaDense.at_positions g
  exact SigmaCross.impossible l p
    (sample l d s p h (j:=0) (by decide)) (sample l d s p h (j:=1) (by decide))
    (sample l d s p h (j:=2) (by decide)) (sample l d s p h (j:=3) (by decide))


def Bound (C k m : ℕ) :=
  ∀ (S : Finset ℕ) (a q : ℕ → ℕ → ℕ), Family C m S a q → k*S.card< m

theorem count (p : SigmaEnvelope.Cap B) (k : ℕ) : ∃ M,∀ m≥ M,Bound (B m) k m := by
  have v (m : ℕ) : ∃ (S : Finset ℕ) (a q : ℕ → ℕ → ℕ),
      Family (B m) m S a q ∧ (k*S.card< m → Bound (B m) k m) := by
    by_cases e : Bound (B m) k m
    · exact ⟨∅,0,0,⟨by simp,by simp,by simp⟩,fun _ => e⟩
    unfold Bound at e
    push Not at e
    obtain ⟨S,a,q,h,n⟩ := e
    exact ⟨S,a,q,h,fun j => (j.not_ge n).elim⟩
  choose T A Q h g using v
  exact eventually_atTop.1 ((sparse p k h).mono fun m => g m)

theorem uniform (k : ℕ) : ∃ d T : ℕ,0<d ∧
    ∀ n≥T,∀ b : ℕ,0<b → b^d ≤ n → Bound b k n := by
  apply SigmaStripCover.diagonal (P:=fun _ n b => Bound b k n) (fun _ _ _ _ _ _ h => h)
  intro B p
  exact ⟨1,eventually_atTop.mpr (count p k)⟩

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


#print axioms sample
#print axioms sparse
#print axioms count
#print axioms uniform
#print axioms segment
end
end SigmaPowerFamily
