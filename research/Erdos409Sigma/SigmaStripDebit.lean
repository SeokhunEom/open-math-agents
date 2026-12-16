import SigmaStripExtend

/-! A subpower difference costs an arbitrarily small positive amount. A fixed violation of the derivative estimate yields a positive contribution. -/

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
open SigmaExcess (Chart point mult excess Row)
variable {q a r b c : ℕ → ℕ} {A P S X Y R : ℕ → ℚ}
variable {y m : U u} {δ : Derivation ℚ (U u) (U u)}

lemma Priced.nearby [Fintype I] (h : Priced l x p) (v : Shift l m y)
    (b : m∈Hull x) (n : y∉Hull x) (s : y∈small (rate_top l)) (u' : 0 < t) :
    Priced l (extend x y) (p+(-t)) := by
  obtain ⟨q,c,d,e⟩ := v
  obtain ⟨w,k⟩ := coordinates (grows h.ind n)
  let D := w (.inr ())
  have f : Fiber x y D := fiber k
  have a : D (variableAt u q)=1 := by
    rw [←e,map_sub,f.own,f.zero b,sub_zero]
  have r : variableAt u q∈Hull (extend x y) := by
    rw [←e]
    exact sub_mem (axis (extend x y) (.inr ())) (inc b)
  apply h.push s f (z:=fun _ : Unit => variableAt u q) (fun _ => r) (fun _ => ne_of_eq_of_ne a one_ne_zero)
  simp only [a]
  apply singleton_offer
  filter_upwards [c,d (t/2) (by positivity)] with i ci hi
  have g := cost_pow (show (q i:ℚ)≠0 by exact_mod_cast ci.ne') 1
  rw [pow_one,log_nat ci.ne'] at g
  exact ⟨ci,by linarith only [g,hi]⟩

lemma quo (X Y : ℕ → ℚ) :
    liftQ u (fun i => X i/Y i) = liftQ u X/liftQ u Y := mk_div X Y

lemma credit {C : ℕ → ℝ}
    (h : ∀ᶠ i in u,Row (C i) (A i) (P i) (S i) (X i) (Y i) (R i))
    (hs : ∀ i,1≤ C i) (ep : δ (liftQ u A)=1)
    (es : δ (liftQ u P)=liftQ u S) (ey : δ (liftQ u X)=liftQ u Y)
    (w : ∀ᶠ i in u,t*rate N i≤ excess (X i) (R i*Y i)-log (C i)) :
    let z := point (liftQ u A) (liftQ u P) (liftQ u X)
    (∀ j,δ (z j)≠0) ∧ Offer u N t (fun j (_ : Unit) => z j)
      (fun j => δ (z j)/z j) := by
  let z := point (liftQ u A) (liftQ u P) (liftQ u X)
  have e (j) : liftQ u (fun i => mult (A i) (P i) (S i) (X i) (Y i) j)=δ (z j)/z j := by
    rcases j with _|(_|_)
    · simpa only [z,mult,point,ep,map_one,Pi.one_apply] using
        (quo (u:=u) (1:ℕ → ℚ) A)
    · simpa only [z,mult,point,es] using (quo (u:=u) S P)
    simpa only [z,mult,point,ey] using (quo (u:=u) Y X)
  constructor
  · intro j g
    have n : liftQ u (fun i => mult (A i) (P i) (S i) (X i) (Y i) j)≠0 :=
      mk_ne_zero.mpr (h.mono fun _ r => (r.ne j).2.1)
    change δ (z j)=0 at g
    apply n
    rw [e,g,zero_div]
  refine offer (A:=fun i j (_ : Unit) => point (A i) (P i) (X i) j)
    (B:=fun i => mult (A i) (P i) (S i) (X i) (Y i)) ?_ e ?_
  · rintro (_|(_|_)) _ <;> rfl
  filter_upwards [h,w] with i r s
  exact ⟨_,s,row (hs i) r⟩

#print axioms Priced.nearby
#print axioms quo
#print axioms credit
end
end SigmaStrip
