import SigmaPeakAdvance

/-! The coarsened p-adic norm permits any subpower loss. -/

namespace SigmaCoarse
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

def Light (p : ℕ) (u : Ultrafilter ℕ) (N j : ℕ → ℕ) := Dash u N (fun i => p^(j i))

def Cheap (p : ℕ) (u : Ultrafilter ℕ) (N : ℕ → ℕ) (a : ℕ → ℚ) :=
  ∃ j, Light p u N j ∧ ∀ᶠ i in u, padicNorm p (a i) ≤ (p:ℚ)^(j i)

omit [Fact p.Prime] in
lemma Light.zero (p : ℕ) (l : Tendsto N u atTop) : Light p u N 0 :=
  by simpa only [Light,Pi.zero_apply,pow_zero] using SigmaRange.const l 1

omit [Fact p.Prime] in
lemma Light.add (h : Light p u N j) (g : Light p u N k) : Light p u N (j+k) := by
  unfold Light at *
  simpa only [Pi.add_apply,pow_add] using h.mul g

omit [Fact p.Prime] in
lemma Light.mul (h : Light p u N j) (m : ℕ) : Light p u N (fun i => j i*m) := by
  intro d
  filter_upwards [h (m*d)] with i hi
  rwa [pow_mul,←pow_mul]

lemma one_le (p : ℕ) [Fact p.Prime] : (1:ℚ)≤p := by
  exact_mod_cast (Fact.out : p.Prime).one_le

lemma Cheap.add (h : Cheap p u N a) (g : Cheap p u N b) : Cheap p u N (a+b) := by
  obtain ⟨j,v,e⟩ := h
  obtain ⟨k,w,f⟩ := g
  refine ⟨_,v.add w,?_⟩
  filter_upwards [e,f] with i t s
  exact SigmaPeak.bound (t.trans (pow_le_pow_right₀ (one_le p) (Nat.le_add_right _ _)))
    (s.trans (pow_le_pow_right₀ (one_le p) (Nat.le_add_left _ _)))

lemma Cheap.mul (h : Cheap p u N a) (g : Cheap p u N b) : Cheap p u N (a*b) := by
  obtain ⟨j,v,e⟩ := h
  obtain ⟨k,w,f⟩ := g
  refine ⟨_,v.add w,?_⟩
  filter_upwards [e,f] with i t s
  rw [Pi.mul_apply,Pi.add_apply,pow_add,padicNorm.mul]
  exact mul_le_mul t s (padicNorm.nonneg _) ((padicNorm.nonneg _).trans t)

#print axioms Light.zero
#print axioms Light.add
#print axioms Light.mul
#print axioms one_le
#print axioms Cheap.add
#print axioms Cheap.mul
end
end SigmaCoarse
