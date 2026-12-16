import SigmaStripBudget

/-! Append one independent input to a priced basis and bound the cost of the very first input. -/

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
variable {q : ℕ → ℕ} {a y : U u} {δ : Derivation ℚ (U u) (U u)}

lemma singleton_offer (h : ∀ᶠ i in u,0 < q i ∧ p * rate N i ≤ -SigmaUltralog.cost (q i:ℚ)) :
    Offer u N p (fun (_ _ : Unit) => variableAt u q) (fun _ => 1/variableAt u q) := by
  apply offer (A:=fun i (_ _ : Unit) => (q i:ℚ)) (B:=fun i (_ : Unit) => 1/(q i:ℚ))
    (fun _ _ => rfl)
  · intro _
    change liftQ u ((1:ℕ → ℚ)/castSeq q) = _
    rw [show liftQ u ((1:ℕ → ℚ)/castSeq q)=liftQ u 1/liftQ u (castSeq q) from mk_div _ _,map_one]
    rfl
  filter_upwards [h] with i v
  exact ⟨_,v.2,singleton (by exact_mod_cast v.1.ne')⟩

lemma begin_at (l : Tendsto N u atTop) (n : ∀ᶠ i in u,N i≤ q i)
    (h : fits u N (variableAt u q)) :
    Priced l (fun _ : Unit => variableAt u q) (-4) := by
  let c := fun _ : Unit => variableAt u q
  have ai : AlgebraicIndependent ℚ c := algebraicIndependent_unique_type_iff.mpr
    (SigmaCopies.unbounded l n)
  obtain ⟨d,k⟩ := coordinates ai
  have smallq : variableAt u q∈small (rate_top l) :=
    mk_mem_bddHeight.mpr ⟨2,SigmaSaturation.twice h⟩
  refine ⟨d,k,fun _ => smallq,Unit,inferInstance,inferInstance,fun _ => c,fun _ => axis c,
    fun _ => ne_of_eq_of_ne k.self one_ne_zero,?_⟩
  simp only [logdet,k.self,Fintype.prod_unique]
  apply singleton_offer
  filter_upwards [n,SigmaSaturation.twice h,l.eventually (eventually_gt_atTop 0)] with i e b w
  have r := w.trans_le e
  have a := cost_pow (show (q i:ℚ)≠0 by exact_mod_cast r.ne') 1
  rw [pow_one] at a
  exact ⟨r,by linarith only [a,b]⟩

variable [Fintype I]

theorem Priced.push [Fintype T] [Nonempty T] (c : Priced l x p)
    (m : y∈small (rate_top l)) (h : Fiber x y δ)
    (g : ∀ i,z i∈Hull (extend x y)) (n : ∀ i,δ (z i)≠0)
    (s : Offer u N t (fun i (_ : Unit) => z i) (fun i => δ (z i)/z i)) :
    Priced l (extend x y) (p+t) := by
  obtain ⟨d,b,v,J,_,_,F,q,a,r⟩ := c
  obtain ⟨w,k⟩ := coordinates (grows b.ai (transverse h))
  let f := fun j : J × T => extend (F j.1) (z j.2)
  have hf : ∀ j i,f j i∈Hull (extend x y) := by
    rintro j (i|i)
    · exact inc (q _ i)
    exact g _
  have nf (j) : ordinary w (f j)≠0 := by
    rw [show f j=extend (F j.1) (z j.2) by rfl,block b k h (q _) (g _)]
    exact mul_ne_zero (a _) (n _)
  have sm : ∀ i,extend x y i∈small (rate_top l) := by
    rintro (i|i)
    · exact v i
    exact m
  refine ⟨w,k,sm,J × T,inferInstance,inferInstance,f,hf,nf,?_⟩
  have e (j : J × T) : logdet w (f j)=logdet d (F j.1)*(δ (z j.2)/z j.2) :=
    factor b k h (q _) (g _)
  have t := Offer.plus (z:=z) (w:=fun i => δ (z i)/z i) r s (fun j => logged.mpr (a j))
    (fun i => div_ne_zero (n i) (fun e => n i (by rw [e,map_zero])))
  exact (congrArg (Offer u N (p+_) f) (funext e)).mpr t

#print axioms singleton_offer
#print axioms begin_at
#print axioms Priced.push
end
end SigmaStrip
