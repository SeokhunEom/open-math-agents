import SigmaStripDebit

/-! On an algebraic pair, any persistent positive excess increases the normalized lower estimate for every independent extension. -/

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
open SigmaSharedFrame (Plane plane_map transport)
open SigmaExcess (Chart point mult excess Row)
variable {I : Type} {u v : Ultrafilter ℕ} {N q a f M : ℕ → ℕ} {l : Tendsto N u atTop}
variable {p t : ℝ} {x : I → U u}

def Spike (l : Tendsto N u atTop) (q a : ℕ → ℕ) (t : ℝ) :=
  variableAt u q∈small (rate_top l) ∧ variableAt u a∈small (rate_top l) ∧
  ∃ (P S X Y R : ℕ → ℚ) (C : ℕ → ℝ) (D : Derivation ℚ (U u) (U u)),
    IsAlgebraic (Plane (variableAt u q) (variableAt u a)) (liftQ u P) ∧
    IsAlgebraic (Plane (variableAt u q) (variableAt u a)) (liftQ u X) ∧
    D (variableAt u q)=0 ∧ D (variableAt u a)=1 ∧ D (liftQ u P)=liftQ u S ∧
    D (liftQ u X)=liftQ u Y ∧ (∀ i,1 ≤ C i) ∧
    (∀ᶠ i in u,Row (C i) (a i) (P i) (S i) (X i) (Y i) (R i)) ∧
    (∀ᶠ i in u,t*rate N i≤ excess (X i) (R i*Y i)-log (C i))

lemma inside {E : Type} [Field E] [CharZero E] {x : I → E} {q a z : E}
    (h : q∈Hull x) (g : a∈Hull x) (m : IsAlgebraic (Plane q a) z) : z∈Hull x := by
  have h' : Plane q a ≤ Hull x := by
    apply adjoin_le_iff.mpr
    rintro w (rfl|e)
    · exact h
    rw [Set.mem_singleton_iff.mp e]
    exact g
  have v := acl_mono h' (mem_acl.mpr m)
  rw [Hull,acl_acl] at v
  exact v

theorem Spike.appendix [Fintype I] (h : Spike l q a t)
    (r : Priced l x p) (b : variableAt u q∈Hull x) (n : variableAt u a∉Hull x) :
    Priced l (extend x (variableAt u a)) (p+t) := by
  obtain ⟨_,m,P,S,X,Y,R,C,D,hP,hX,dq,da,es,ey,c,g,w⟩ := h
  obtain ⟨d,k⟩ := coordinates (grows r.ind n)
  let δ := d (.inr ())
  have j : Fiber x (variableAt u a) δ := fiber k
  have dq' : δ (variableAt u q)=D (variableAt u q) := (j.zero b).trans dq.symm
  have da' : δ (variableAt u a)=D (variableAt u a) := j.own.trans da.symm
  have eq (y) (hy : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) y) :
      δ y=D y := transport (RingHom.id (U u)) δ D hy dq' da'
  obtain ⟨nz,z⟩ := credit (A:=castSeq a) g c (show δ (liftQ u (castSeq a))=1 from j.own)
    ((eq _ hP).trans es) ((eq _ hX).trans ey) w
  apply r.push m j _ nz z
  have u' : variableAt u a∈Hull (extend x (variableAt u a)) :=
    axis (extend x (variableAt u a)) (.inr ())
  rintro (_|(_|_))
  · exact u'
  · exact inside (inc b) u' hP
  exact inside (inc b) u' hX

theorem Spike.pair [Fintype I] {y : U u} (h : Spike l q a t)
    (r : Priced l x p) (b : y∈Hull x) (s : Shift l y (variableAt u q))
    (n : Free x (variableAt u q) (variableAt u a)) (ht : 0 < t) :
    Priced l (two x (variableAt u q) (variableAt u a)) (p+t/2) := by
  have v := r.nearby s b n.left h.1 (half_pos ht)
  rw [show p+t/2=p+(-(t/2))+t by ring]
  exact h.appendix v (axis (extend x (variableAt u q)) (.inr ())) n.right

#print axioms inside
#print axioms Spike.appendix
#print axioms Spike.pair
end
end SigmaStrip
