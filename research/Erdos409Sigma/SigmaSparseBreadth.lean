import SigmaSparseDiagonal

/-! At a dense set of transitions with independent output coordinates, each input admits either large fibres or an algebraically wide strip projection. -/

namespace SigmaLabels
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaLinear (Batch slope)
variable {u : Ultrafilter ℕ} {N x y r b p C : ℕ → ℕ}
variable {c : ℕ → Tag} {n d m k e t : ℕ}
variable {o : Bool} {i j l : ℕ}
open SigmaGenericPair (pair)
open SigmaNewton (Row Grid Track)
variable {M : ℕ → ℕ} {g : ℕ → ℕ → ℕ}
open SigmaStrip (Wide)
open SigmaCross (Broad)

lemma fits (l : Tendsto N u atTop) (a : SigmaEnvelope.Cap C)
    (w : ∀ᶠ i in u,x i≤ C (N i)*N i ∧ y i≤ C (N i)*N i) :
    ∀ᶠ i in u,SigmaMoving.Sizes (N i) 2 (x i,y i) := by
  filter_upwards [w,l.eventually (power a (by decide : 0<1)),l.eventually (eventually_gt_atTop 0)]
    with i s e t
  rw [pow_one] at e
  have g := Nat.mul_le_mul_right (N i) e
  rw [←pow_two] at g
  exact ⟨(s.1.trans g).trans (Nat.pow_le_pow_right t (by decide : 2≤42)),s.2.trans g⟩

theorem broad (l : Tendsto N u atTop) (a : SigmaEnvelope.Cap C) (f : Full u N)
    (z : Distinct u N x y) (d : AlgebraicIndependent (Base l) (pair u r b))
    (w : ∀ᶠ i in u,Row o (C (N i)) (N i) (x i) (y i) (r i) (b i)) :
    Broad u N x y r b := by
  by_contra h
  have v : ¬Few u N x := fun t => h (Or.inl (t.rich f z))
  obtain ⟨ey,hy⟩ := curve l (show ¬Wide u N x y from fun m =>
    h (Or.inr ⟨y,m,Or.inl rfl⟩)) v
  obtain ⟨er,hr⟩ := curve l (show ¬Wide u N x r from fun m =>
    h (Or.inr ⟨r,m,Or.inr (Or.inl rfl)⟩)) v
  obtain ⟨eb,hb⟩ := curve l (show ¬Wide u N x b from fun m =>
    h (Or.inr ⟨b,m,Or.inr (Or.inr rfl)⟩)) v
  let e := ey+er+eb+1
  have p : 0<e := Nat.succ_pos _
  have j := bins p a (w.mono fun _ g => g.hx.2)
  have t : ∀ i,(bin e N x i).1=N i := fun _ => rfl
  obtain ⟨A⟩ := chart l t j v (fits l a (w.mono fun _ g => ⟨g.hx.2,g.hy.2⟩)) (hy e (by omega) j)
  obtain ⟨R⟩ := chart l t j v (fits l a (w.mono fun _ g => ⟨g.hx.2,g.hr.2⟩)) (hr e (by omega) j)
  obtain ⟨B⟩ := chart l t j v (fits l a (w.mono fun _ g => ⟨g.hx.2,g.hb.2⟩)) (hb e (by omega) j)
  exact blocked l a d (packets l p a v w A R B)

#print axioms fits
#print axioms broad
end
end SigmaLabels
