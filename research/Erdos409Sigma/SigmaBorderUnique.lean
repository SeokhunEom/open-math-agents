import SigmaBorderExclusive

/-! Uniqueness at exponent four, allowing subpower losses and arbitrary regular alternate outputs. -/

namespace SigmaBorder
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
open SigmaCombine (triple ok)
open SigmaOrbit (boundedHeight)
variable {α β γ : ℝ} {f g h : U u}
open SigmaPlace (invertible nat_place oust)
variable {A₀ A₁ A₂ A₃ : U u}
open SigmaJacobianPlane (plane plane_act coord eval_coord)
open SigmaBracketBound (fieldAt)
open SigmaOrbit (piece)
variable {L₀ : Set (U u)}

theorem unique (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (e : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i))
    (p : ∀ᶠ i in u,z i%3=2)
    (cap : Tiny u (rate N) (fun i => rate b i+2*rate r i-4*rate N i))
    (many : Broad u N (SigmaTables.input a q)) (i : Generic l k (pair u a q))
    (ar : variableAt u r∈belongs l a q) (az : variableAt u z∈belongs l a q)
    (tiny : t∈Base l) (n : t≠0)
    (eq : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y)
    (ax : x∈belongs l a q) (ay : y∈belongs l a q) (hx : x∈regular l)
    (hy : y∈regular l) (high : High u N 1 y) : t=1 := by
  have g : SigmaLookup.Short k u N plain := by
    refine ⟨fun _ => {()},?_,by simp [plain]⟩
    filter_upwards [eventually_ge_atTop 1] with m h
    simpa using h
  obtain ⟨P,Q,m,h⟩ := SigmaTables.axes_exist (SigmaTables.original i)
  have v : Extension a q r b z c P Q :=
    ⟨⟨s,many,i plain g,m,cap,ar⟩,e,p,az⟩
  by_contra d
  exact v.exclusive h i (x:=x) (y:=y) (t:=t)
    ⟨tiny,n,d,eq,⟨ax,hx⟩,⟨ay,hy⟩,high⟩

#print axioms unique
end
end SigmaBorder
