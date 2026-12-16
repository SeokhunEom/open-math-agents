import SigmaSharpCeiling

/-! A violation survives all cancellations in one of the disjoint prime bands. -/

namespace SigmaSharp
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
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaTables (Broad plain coords input atIndex record)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : ℕ → ℚ} {k m n D K : ℕ} {ε : ℝ} {B : ℕ → ℝ}
open SigmaDouble

lemma offers (l : Tendsto N u atTop) (e : 0<ε)
    (st : ∀ᶠ i in u,SigmaThreeMin.Step (N i) (q i) (a i) (r i) (b i))
    (dx : ∀ᶠ i in u,den (x i) ≤ rate N i) (dy : ∀ᶠ i in u,den (y i) ≤ rate N i)
    (p : ∀ᶠ i in u,3*ε*rate N i < price (a i) (q i) (r i) (x i) (y i) (z i)+rate N i) :
    WidePay u N a q r x y z ε := by
  by_contra h
  obtain ⟨m,v⟩ := exists_nat_gt ((9+ε)/ε)
  obtain ⟨K,g⟩ := SigmaSieveHash.affine_selection true (by decide) 6 1
  have t : ¬pays u N a q r x y z ε 1 K := fun b => h ⟨1,K,g,b⟩
  unfold pays at t
  obtain ⟨i,w,s,d,f,y',h'⟩ := ((gather e p h m 1).and (st.and (dx.and (dy.and
    ((Ultrafilter.eventually_not.mpr t).and ((rate_top l).eventually (eventually_gt_atTop 0))))))).exists
  push Not at y'
  obtain ⟨M,E,k⟩ := y'
  have c := ceiling s.dst.qp.pos (Nat.zero_lt_of_lt E.pos)
    (by simpa only [Nat.cast_ofNat,rate] using log_power s.src.ap.pos s.src.other)
    (by simpa only [Nat.cast_ofNat,rate] using log_power s.src.qp.pos s.src.base) d f k
  obtain ⟨D,r,_,a⟩ := w
  have j := (a.trans (log_le_nat (Nat.pos_of_dvd_of_pos r (z i).den_pos)
    (Nat.le_of_dvd (z i).den_pos r))).trans c
  exact (mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp v) h').not_ge j

#print axioms offers
end
end SigmaSharp
