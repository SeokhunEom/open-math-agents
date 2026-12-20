import SigmaGapsReturn
import SigmaGapsPopulation

/-! Every listed colouring at full density returns to the same colour and set at a short lag. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

lemma shorter (L : Tendsto N u atTop) (x : Dash u N b) : ∀ᶠ i in u,b i<N i := by
  filter_upwards [x.succ L 1] with i e
  simpa only [pow_one,Pi.add_apply,Pi.one_apply] using! e

theorem Population.returns (s : Population u N p) {A Q : ℕ → ℕ → ℕ}
    (shift : ∀ i j h,N j=N i → p j=p i+h →
      ∀ k,A j k=A i (k+h) ∧ Q j k=Q i (k+h)) :
    SigmaRepeat.Returns u N A Q := by
  intro X c m P t
  let b := lag N p P c
  have d : Dash u N b := by
    apply spread (C:=1) s.top s.full m (intervals s.separate)
    filter_upwards [t,s.mid,s.top.eventually (eventually_gt_atTop 0)] with i h z w
    exact ⟨h,by omega⟩
  have v : ∀ᶠ i in u,Later N p P c i (b i) :=
    (shorter s.top d).mono fun _ => occurs
  choose! f a y z w using fun i (t : Later N p P c i (b i)) => t.2
  exact ⟨b,f,d,v.mono fun i e => ⟨e.1,a i e,z i e,y i e,shift _ _ _ (y i e) (w i e)⟩⟩

#print axioms shorter
#print axioms Population.returns
end
end SigmaGaps
