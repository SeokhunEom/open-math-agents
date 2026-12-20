import SigmaCapacityWindow

/-! Joint derivative bound on the expanded window. -/

namespace SigmaCapacity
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}
open SigmaSharp (factor area derivatives output components cancel divide_num)
open SigmaThreeMin (Step)
variable {M T : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}
open SigmaBand (margin)
variable {X Y D H : U u}
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}
open SigmaClean (expr step evaluate inverse scale integral expr_bound cancel incompatible lower slopes reserve)

lemma debit (f : Window a q r b P Q) (e : margin u N η a q r)
    (g : x ∈ belongs l a q)
    (z : ∀ᶠ i in u,den (x.rep i) ≤ 2*ε*rate N i) (a₀ : 2*ε ≤ 1) (p : 0 ≤ η+4*ε) :
    Budget u N (η+4*ε) (debt (rel P r x)) := by
  intro δ k
  by_cases h : rel P r x=0
  · filter_upwards [mk_eq_zero.mp (show liftQ u (rel P r x).rep=0 by rwa [mk_rep]),
      (rate_top l).eventually (eventually_gt_atTop 0)] with i v w
    rw [debt,v,Rat.den_zero,Nat.cast_one,Real.log_one]
    exact mul_nonneg (p.trans k.le) w.le
  have v : rel P r x=jac P Q (variableAt u r) x (variableAt u q) := by
    rw [jac,show Q (variableAt u q)=1 from f.basis.2.2.2,
      show P (variableAt u q)=0 from f.basis.2.1,mul_one,mul_zero,sub_zero,rel]
  have t : ∀ᶠ i in u,den (x.rep i) ≤ rate N i := by
    filter_upwards [z,(rate_top l).eventually (eventually_gt_atTop 0)] with i b c
    exact b.trans (mul_le_of_le_one_left c.le a₀)
  have d := SigmaSharp.basic (Y:=variableAt u q) f.step f.many f.free f.basis (mem_acl.mp g)
    (mem_acl.mp (source_mem l a q false)) t
    (by simpa only [variableAt,one_mul] using SigmaSharp.negligible (nat_mem l q) 1 (by norm_num))
    v h (δ-(η+4*ε)) (sub_pos.mpr k)
  filter_upwards [e,d,z,eventually_rep_mk u (fun i => (q i:ℚ))] with i m n w s
  change (variableAt u q).rep i=(q i:ℚ) at s
  rw [s,SigmaSharp.price] at n
  have a₁ := le_max_left (log (r i)-log (a i)-log (q i))
    (log ((rel P r x).rep i:ℝ)-log (x.rep i:ℝ)-log (q i:ℚ))
  have g₁ : den (q i:ℚ) ≤ 0 := den_nat _
  have u₀ := den_eq ((rel P r x).rep i)
  unfold SigmaDenominators.cost at u₀
  unfold rate at m n w ⊢
  unfold debt
  linarith only [m,n,w,g₁,a₁,u₀]

lemma budget (f : Window a q r b P Q) (e : margin u N η a q r)
    (g : x ∈ belongs l a q) (h : y ∈ belongs l a q)
    (s : Fit u B K x) (t : Fit u B K y)
    (v : ∀ᶠ i in u,log (K i) ≤ ε*rate N i) (a₀ : 2*ε ≤ 1) (p : 0 ≤ η+4*ε) :
    Budget u N (η+4*ε) (both (rel P r x) (rel P r y)) := by
  apply SigmaCombine.pair_bound l p
  intro j
  have c : rel P r (x+j*y)=rel P r x+j*rel P r y := by
    simp only [rel,map_add,Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,mul_zero,add_zero]
    ring
  rw [←c]
  exact debit f e (add_mem g (mul_mem (_root_.natCast_mem _ j) h)) (slopes s t j v) a₀ p

#print axioms debit
#print axioms budget
end
end SigmaCapacity
