import SigmaBorderSizes
import SigmaBorderCost
import SigmaBorderBilinear

/-! Lower exponents, including the lower bound for nonzero regular values. -/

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

def High (u : Ultrafilter ℕ) (N : ℕ → ℕ) (α : ℝ) (x : U u) :=
  ∀ β : ℝ,β<α → ∀ᶠ i in u,β*rate N i ≤ log (x.rep i:ℝ)

lemma High.down (i : High u N α x) (q : β≤α) : High u N β x :=
  fun _ j => i _ (j.trans_le q)

lemma tight (l : Tendsto N u atTop) (i : High u N α x) (j : Scale u N β x) :
    α≤β := by
  by_contra! h
  obtain ⟨c,v,d⟩ := exists_between h
  obtain ⟨e,s,m⟩ := exists_between d
  obtain ⟨n,p,w,z⟩ := ((i _ m).and ((j _ v).and
    ((rate_top l).eventually (eventually_gt_atTop 0)))).exists
  exact (mul_lt_mul_of_pos_right s z).not_ge (p.trans w)

lemma high_of_regular (h : x∈regular l) (g : x≠0) : High u N 0 x := by
  intro b s
  filter_upwards [SigmaSharp.negligible h _ (neg_pos.mpr s),
    mk_ne_zero.mp (show liftQ u x.rep≠0 by rwa [mk_rep])] with i a c
  linarith only [a,num_nonneg c]

lemma high_nat (v : ∀ᶠ i in u,N i≤a i) (k : ∀ᶠ i in u,0<N i) :
    High u N 1 (variableAt u a) := by
  intro b s
  filter_upwards [v,k,eventually_rep_mk u (fun i => (a i:ℚ))] with i h p j
  change (variableAt u a).rep i=(a i:ℚ) at j
  rw [j,Rat.cast_natCast]
  exact (mul_le_of_le_one_left (Real.log_natCast_nonneg _) s.le).trans (log_le_nat p h)

lemma High.nz (l : Tendsto N u atTop) (v : High u N α x) (k : 0<α) : x≠0 := by
  intro e
  rw [e] at v
  exact k.not_ge (tight l v (Scale.zero le_rfl))

#print axioms High.down
#print axioms tight
#print axioms high_of_regular
#print axioms high_nat
#print axioms High.nz
end
end SigmaBorder
