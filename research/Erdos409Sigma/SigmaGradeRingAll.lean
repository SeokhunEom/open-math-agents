import SigmaDirectionsAll

/-! Basic filtered ring operations on rational sequences with subpower denominators. -/

namespace SigmaGradeRing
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
open SigmaIntersection
open SigmaGenericPair (variableAt)
open SigmaExcess SigmaSum

variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {m n : ℕ}

lemma test {v : ℕ → ℚ} : Grade l (liftQ u v) m ↔ liftQ u v∈regular l ∧
    Tiny u (rate N) (fun i => height (v i)-m*rate N i) := by
  unfold Grade Tiny
  refine and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact eventually_congr ((eventually_rep_mk u v).mono fun _ h => by simp only [liftQ,h])

lemma combine (a : Grade l x m) (b : Grade l y n) : Grade l (x*y) (m+n) := by
  have g := mul_mem a.1 b.1
  have t := a.2.add b.2
  rw [←mk_rep x,←mk_rep y,←map_mul] at g ⊢
  refine test.mpr ⟨g,t.mono (.of_forall fun i => ?_)⟩
  rw [Pi.mul_apply,Nat.cast_add]
  linarith only [height_mul_le (x.rep i) (y.rep i)]

lemma smaller (a : Grade l x m) (b : Grade l y m) : Grade l (x-y) m := by
  have g := sub_mem a.1 b.1
  rw [←mk_rep x,←mk_rep y,←map_sub] at g ⊢
  refine test.mpr ⟨g,?_⟩
  intro ε e
  have v : 0< ε/3 := by positivity
  have d := mem_regular.mp g
  rw [cheap_mk] at d
  filter_upwards [a.2 _ v,b.2 _ v,d _ v,Tiny.const (rate_top l) (log 2) _ v]
    with i k j z s
  simp only [Pi.sub_apply] at z ⊢
  rw [split_height,den_eq]
  have m' := size_sub (x.rep i) (y.rep i)
  have p := SigmaJacobianClosure.size_height (x.rep i)
  have q := SigmaJacobianClosure.size_height (y.rep i)
  rcases max_choice (size (x.rep i)) (size (y.rep i)) with f|f <;> rw [f] at m' <;>
    linarith only [k,j,z,s,m',p,q]

#print axioms test
#print axioms combine
#print axioms smaller
end
end SigmaGradeRing

/-! Divide by a multiple of the scale when the quotient has subpower denominator. -/

namespace SigmaGradeRing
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
open SigmaIntersection
open SigmaGenericPair (variableAt)
open SigmaExcess SigmaSum

variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {m n : ℕ}

lemma lower (g : Grade l (variableAt u p*x) (m+1))
    (w : x∈regular l) (h : ∀ᶠ i in u,N i≤ p i) : Grade l x m := by
  have z : Tiny u (rate N) (fun i => height ((p i:ℚ)*x.rep i)-↑(m+1:ℕ)*rate N i) := by
    rw [←mk_rep x,variableAt,←map_mul] at g
    exact (test.mp g).2
  refine ⟨w,?_⟩
  intro ε e
  have v : 0< ε/2 := by positivity
  filter_upwards [z _ v,mem_regular.mp w _ v,h,l.eventually (eventually_gt_atTop 0)]
    with i t c b n
  unfold rate at *
  have n0 : 0≤ log (N i) := Real.log_nonneg (by exact_mod_cast n)
  have r0 := n.trans_le b
  have d : log (N i)≤ log (p i) := Real.log_le_log (by positivity) (by exact_mod_cast b)
  rw [split_height,den_eq]
  rw [Nat.cast_add,Nat.cast_one] at t
  have j : size (x.rep i)≤ m*log (N i)+ε/2*log (N i) := by
    have nn : 0≤ (m:ℝ)*log (N i)+ε/2*log (N i) := by positivity
    apply max_le nn
    by_cases f : x.rep i=0
    · simpa [f] using nn
    have o := (show log (((p i:ℚ)*x.rep i:ℚ):ℝ)≤ size ((p i:ℚ)*x.rep i) from le_max_right ..)
    rw [Rat.cast_mul,Rat.cast_natCast,Real.log_mul (by positivity) (by exact_mod_cast f)] at o
    linarith only [t,d,o,SigmaJacobianClosure.size_height ((p i:ℚ)*x.rep i)]
  linarith only [c,j]

lemma plus (a : Grade l x m) (b : Grade l y m) : Grade l (x+y) m := by
  simpa using smaller a (smaller (zero_grade l _) b)

lemma scalar (a : x∈Base l) (b : Grade l y m) : Grade l (x*y) m := by
  simpa using combine (grade_zero.mpr a) b

lemma raise (a : Grade l x m) (h : m≤ n) : Grade l x n := by
  refine ⟨a.1,a.2.mono ?_⟩
  filter_upwards [l.eventually (eventually_gt_atTop 0)] with i p
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.log_nonneg (by exact_mod_cast p))

#print axioms lower
#print axioms plus
#print axioms scalar
#print axioms raise
end
end SigmaGradeRing

/-! The derivations preserving the filtration are closed under Lie brackets and multiplication by degree zero elements of the field. -/

namespace SigmaGradeRing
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
open SigmaIntersection
open SigmaGenericPair (variableAt)
open SigmaExcess SigmaSum

variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {m n : ℕ}

variable {K : IntermediateField ℚ (U u)} {D E : Derivation ℚ (U u) (U u)}

lemma small_derivative (h : Safe l K D) (a : x∈K) (w : x∈Base l) : D x∈Base l :=
  grade_zero.mp (h.grade x a 0 (grade_zero.mpr w))

lemma safe_sub (h : Safe l K D) (g : Safe l K E) : Safe l K (D-E) := by
  refine ⟨fun y a => sub_mem (h.stable y a) (g.stable y a),?_⟩
  exact fun y a m s => smaller (h.grade y a m s) (g.grade y a m s)

lemma safe_mul (h : Safe l K D) (a : x∈K) (w : x∈Base l) : Safe l K (x • D) := by
  refine ⟨fun y p => mul_mem a (h.stable y p),?_⟩
  exact fun y p m s => scalar w (h.grade y p m s)

lemma safe_lie (h : Safe l K D) (g : Safe l K E) : Safe l K ⁅D,E⁆ := by
  refine ⟨fun y a => sub_mem (h.stable _ (g.stable y a)) (g.stable _ (h.stable y a)),?_⟩
  intro y a m s
  exact smaller (h.grade _ (g.stable y a) m (g.grade y a m s))
    (g.grade _ (h.stable y a) m (h.grade y a m s))

#print axioms small_derivative
#print axioms safe_sub
#print axioms safe_mul
#print axioms safe_lie
end
end SigmaGradeRing
