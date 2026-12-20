import SigmaCapacityAvoid

/-! The local separation and derivative elimination hold throughout the open margin. -/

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

lemma change (f : Window a q r b P Q) (m : t∈constants l) (n : t≠0)
    (v : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y) :
    variableAt u r * phi (t*variableAt u q) =
      y*t^2*(y*rel P r x+2*x*rel P r y) := by
  have s : x*y^2*t^2+t^2=(variableAt u a+t^2)*phi (t*variableAt u q) := by
    unfold SigmaCorrespondence.Step at v
    field_simp at v
    linear_combination v
  have i : P t=0 := P.map_algebraMap ⟨_,m⟩
  have j : P (variableAt u q)=0 := f.basis.2.1
  have k : P (variableAt u a)=1 := f.basis.1
  have g := congrArg P s
  simp only [phi,pow_two,map_add,Derivation.leibniz,Derivation.map_one_eq_zero,
    smul_eq_mul,i,j,k,mul_zero,mul_one,add_zero,zero_add] at g
  unfold rel phi
  linear_combination -(variableAt u r)*g

lemma division (f : Window a q r b P Q) (m : t∈constants l) (n : t≠0)
    (v : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y) (D : U u) :
    ((variableAt u a+t^2)*(y*(D*rel P r x)+2*x*(D*rel P r y))
       - D*variableAt u r*x*y)*y=D*variableAt u r := by
  have s := change f m n v
  have e : variableAt u a+t^2=(variableAt u a/t^2+1)*t^2 := by field_simp
  rw [e]
  unfold SigmaCorrespondence.Step at v
  linear_combination -(D*(variableAt u a/t^2+1))*s - D*(variableAt u r)*v

lemma avoid (f : Window a q r b P Q) (m : t∈constants l) (n : t≠0) (h : t≠1)
    (v : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y)
    (k : x∈ringAt l) (j : y∈ringAt l) : y⁻¹∈place u r := by
  by_contra e
  have z := prime_nz f.prime
  have c : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x
      (y/variableAt u r*variableAt u r) := by rwa [div_mul_cancel₀ _ z]
  have g : SigmaCorrespondence.Separates (constants l) (place u r)
      (variableAt u q) (variableAt u r) := f.avoid
  exact h (g.unique (SigmaBracketBound.step f.step) c n z m (f.ring (scalar m))
    (fall_mem f.prime e (f.ring j)) (f.ring (SigmaTables.includes (nat_mem l _)))
    (f.ring k) (f.ring (SigmaTables.includes (nat_mem l _)))
    (f.ring (SigmaTables.includes (nat_mem l _))))

#print axioms change
#print axioms division
#print axioms avoid
end
end SigmaCapacity
