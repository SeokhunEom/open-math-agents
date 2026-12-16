import SigmaStripScore

/-! A normalized lower estimate for a finite family of local choices. The relative Jacobian bound forces every such estimate to be nonpositive. -/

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
open ArithmeticJacobian hiding logdet
open SigmaSum
variable {I J T : Type} {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {p t : ℝ} {x : I → U u} {F : J → I → U u} {D : J → U u} {z w : T → U u}

def Offer (u : Ultrafilter ℕ) (N : ℕ → ℕ) (p : ℝ) (F : J → I → U u) (D : J → U u) :=
  ∀ᶠ n in u,∃ L, p * rate N n ≤ L ∧
    Score L (fun j i => (F j i).rep n) (fun j => (D j).rep n)

lemma offer [Finite I] [Finite J] {A : ℕ → J → I → ℚ} {B : ℕ → J → ℚ}
    (a : ∀ j i,liftQ u (fun n => A n j i)=F j i)
    (b : ∀ j,liftQ u (fun n => B n j)=D j)
    (h : ∀ᶠ n in u,∃ L,p * rate N n ≤ L ∧ Score L (A n) (B n)) : Offer u N p F D := by
  have v := eventually_all.mpr fun j => eventually_all.mpr fun i => mk_eq_iff.mp (a j i)
  have w := eventually_all.mpr fun j => mk_eq_iff.mp (b j)
  filter_upwards [v,w,h] with i r s k
  simp only [←r,←s]
  exact k

lemma Offer.plus [Finite J] [Finite T] (h : Offer u N p F D)
    (b : Offer u N t (fun j (_ : Unit) => z j) w)
    (nd : ∀ j,D j≠0) (nw : ∀ i,w i≠0) :
    Offer u N (p+t) (fun j : J × T => extend (F j.1) (z j.2))
      (fun j => D j.1*w j.2) := by
  have e := eventually_all.mpr fun j => eventually_all.mpr fun i => rep_mul (D j) (w i)
  filter_upwards [h,b,e,eventually_all.mpr (fun j => away (nd j)),
    eventually_all.mpr (fun i => away (nw i))] with i r s k c d
  obtain ⟨l,a,x⟩ := r
  obtain ⟨m,p,y⟩ := s
  refine ⟨l+m,by rw [add_mul];exact add_le_add a p,?_⟩
  have eq (j : J × T) :
      (fun t => (extend (F j.1) (z j.2) t).rep i)=
      extend (fun t => (F j.1 t).rep i) ((z j.2).rep i) := by
    funext t
    cases t <;> rfl
  simp only [k]
  rw [funext eq]
  exact x.enlarge y c d

variable [Fintype I]

def Priced (l : Tendsto N u atTop) (x : I → U u) (p : ℝ) :=
  ∃ d, Coordinates x d ∧ (∀ i,x i∈small (rate_top l)) ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (F : J → I → U u),
      (∀ j i,F j i∈Hull x) ∧ (∀ j,ordinary d (F j)≠0) ∧
      Offer u N p F (fun j => logdet d (F j))

lemma Priced.ind (h : Priced l x p) : AlgebraicIndependent ℚ x := by
  obtain ⟨_,h,_⟩ := h
  exact h.ai

theorem Priced.nonpos (h : Priced l x p) : p≤0 := by
  obtain ⟨d,k,a,J,_,_,F,b,n,r⟩ := h
  by_contra! m
  have ht := rate_top l
  have off := k.budget ht a b n (p/2) (by positivity)
  have nv := eventually_all.mpr fun j => eventually_all.mpr fun i => away (nonzero (n j) i)
  have z := ht.eventually (eventually_gt_atTop ((charge ℚ ℚ)/(p/2)))
  obtain ⟨i,⟨L,w,v⟩,e,g,b'⟩ := (r.and (off.and (nv.and z))).exists
  have u := v.upper g e
  have q := (div_lt_iff₀' (by positivity : 0 < p/2)).mp b'
  linarith only [q,u,w]

#print axioms offer
#print axioms Offer.plus
#print axioms Priced.ind
#print axioms Priced.nonpos
end
end SigmaStrip
