import SigmaRecoverMotion

/-! The first and third bases of any broad sample in the stated power range are independent over the full table field. -/

namespace SigmaRecover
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open MvPolynomial SigmaPlace
open SigmaCofactor (shift)
open SigmaTables (coords)
variable {j : ℕ}

lemma district (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i))
    (n : ∀ j≤2,narrow u N A R j) (l : Tendsto N u atTop) :
    ∀ᶠ i in u,SigmaBranch.district (N i) (A i) (R i) := by
  filter_upwards [s,(n 0 (by decide)).1.cube l,(n 0 (by decide)).2.cube l,
    (n 1 (by decide)).1.cube l,(n 1 (by decide)).2.cube l,
    (n 2 (by decide)).1.cube l] with i h p q a b c
  refine ⟨h,p,q,a,b,?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul a c).trans (by rw [←pow_add])

lemma small_base (l : Tendsto N u atTop) (h : near u N q) :
    variableAt u q ∈ small (rate_top l) := by
  apply mk_mem_bddHeight.mpr
  refine ⟨(5:ℕ),?_⟩
  filter_upwards [h,h.cube l] with i g p
  change height (q i:ℚ) ≤ ((5:ℕ):ℝ)*log (N i)
  rw [log_nat g.1.ne',←Real.log_pow,←Nat.cast_pow]
  exact log_le_nat g.1 ((Nat.le_self_pow (by decide : 3≠0) (q i)).trans p)

theorem outer (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i)) (d : Broad u N (start R A 0))
    (n : ∀ j≤2,narrow u N A R j) :
    AlgebraicIndependent (lookup l plain) (pair u (atIndex R 0) (atIndex R 2)) := by
  have g := SigmaSharp.independent l s d (j:=0) (by decide) (n _ (by decide))
  have h := SigmaSharp.independent l s d (j:=1) (by decide) (n _ (by decide))
  obtain ⟨P,Q,f,m⟩ := SigmaTables.axes_exist g
  have k := walk s d g h (fun j p => (n j p).1) (fun j p => (n j p).2) f
  have t := district s n l
  obtain ⟨D,E,v⟩ := window l (t.mono fun _ a => SigmaBranch.first a) d
  obtain ⟨F,G,e⟩ := window l (SigmaBranch.second t) (forward s d 1 (by decide))
  have j := motion k {v with basis:=f} e m
  apply SigmaTables.arbitrary (skip_pair {v with basis:=f} j)
  intro i
  cases i
  · exact small_base l (n 2 (by decide)).2
  exact small_base l (n 0 (by decide)).2

#print axioms district
#print axioms small_base
#print axioms outer
end
end SigmaRecover
