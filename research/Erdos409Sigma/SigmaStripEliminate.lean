import SigmaStripTransfer

/-! The first input is charged just once. Each additional pair gains at least half the common excess. -/

namespace SigmaStrip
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
variable {u v : Ultrafilter ℕ} {N q a x : ℕ → ℕ} {k : ℕ} {y : ℕ → List ℕ}
variable {l : Tendsto N u atTop} {t : ℝ}

theorem Trail.account (h : Trail u v N q a x k y) (s : Spike l q a t)
    (b : ∀ᶠ i in u,N i≤ q i) (m : fits u N (variableAt u q)) (ht : 0 < t) :
    ∃ (I : Type) (_ : Fintype I) (w : I → U v),
      Priced (l.comp h.root) w (-4 + k*(t/2)) ∧ variableAt v (q ∘ x)∈Hull w ∧
      ∀ i,w i∈fieldOf v (key x y) := by
  induction k generalizing y with
  | zero =>
    have p : fits v (N ∘ x) (variableAt v (q ∘ x)) := by
      apply fits_mk.mpr
      intro ε e
      exact h.root.eventually (fits_mk.mp m ε e)
    let c := fun _ : Unit => variableAt v (q ∘ x)
    refine ⟨Unit,inferInstance,c,?_,axis c (),fun _ => from_label v (key x y) (q ∘ Prod.fst)⟩
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact begin_at (l.comp h.root) (h.root.eventually b) p
  | succ k ih =>
    obtain ⟨I,uI,w,z,p,d⟩ := ih h.prev
    have r := h.skip.free z.ind d
    have f := s.project (l.comp h.root) h.next h.eq
    have a' := f.pair z p (h.gap _) r ht
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    refine ⟨_,inferInstance,_,a',early p,?_⟩
    rintro ((i|_)|_)
    · exact suffix_le v x y (d i)
    · exact suffix_at v x q y
    exact suffix_at v x a y

theorem Wide.exclude (g : Wide u N q a) (b : ∀ᶠ i in u,N i≤ q i)
    (m : fits u N (variableAt u q)) (s : Spike l q a t) (ht : 0 < t) : False := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/(t/2))
  obtain ⟨v,x,y,h⟩ := g.trail k
  obtain ⟨_,_,_,p,_⟩ := h.account s b m ht
  have a := (div_lt_iff₀ (half_pos ht)).mp hk
  linarith only [p.nonpos,a]

#print axioms Trail.account
#print axioms Wide.exclude
end
end SigmaStrip
