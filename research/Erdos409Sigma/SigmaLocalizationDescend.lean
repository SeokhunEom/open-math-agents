import SigmaLocalizationNormalize

/-! Differentiation descends modulo the next prime on fractions. -/

namespace SigmaLocalization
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
open SigmaPlace (Window place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)

lemma stable (f : Window a q r b P Q) (v : variableAt u r∈bounded l)
    (h : x∈fractions l a q) (s : x/variableAt u r∈place u r) :
    tangent r P Q x/variableAt u r∈place u r := by
  have g : x∈place u r := by
    have e := mul_mem s (f.ring (SigmaTables.includes (nat_mem l r)))
    change x/variableAt u r*variableAt u r∈place u r at e
    rwa [div_mul_cancel₀ _ (prime_nz f.prime)] at e
  obtain ⟨y,k,n,j,t⟩ := normalize f v h g
  have b := f.tangent_table (chart_mem.mp k).1.1 (chart_mem.mp k).2
  have e := f.stable (chart_mem.mp t).1.1 (chart_mem.mp t).2
    (by rw [mul_comm, mul_div_assoc];exact mul_mem (f.ring (chart_mem.mp k).2) s)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_div,mul_comm x,
    mul_div_assoc,mul_div_assoc] at e
  have d := sub_mem e (mul_mem b s)
  rw [add_sub_cancel_left] at d
  simpa only [inv_mul_cancel_left₀ n] using mul_mem j d

lemma evaluated {K : Subring (U u)} (k : ∀ t∈constants l,t∈K)
    (h : x∈K) (p : Polynomial (constants l)) : aeval x p∈K := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add];exact add_mem a b
  | monomial n a => rw [aeval_monomial];exact mul_mem (k _ a.property) (pow_mem h _)

lemma derive (f : Window a q r b P Q) (v : variableAt u r∈bounded l)
    (h : x∈fractions l a q) (e : tangent r P Q x≠0) (b : (tangent r P Q x)⁻¹∈place u r)
    (p : Polynomial (constants l))
    (s : aeval x p/variableAt u r∈place u r) :
    aeval x (derivative p)/variableAt u r∈place u r := by
  have i : aeval x p ∈ fractions l a q :=
    evaluated (K:=(fractions l a q).toSubalgebra.toSubring)
      (fun z d => (fractions l a q).algebraMap_mem ⟨z,d⟩) h p
  have a := stable f v i s
  rw [Derivation.map_aeval,smul_eq_mul,mul_comm,mul_div_assoc] at a
  simpa only [inv_mul_cancel_left₀ e] using mul_mem b a

#print axioms stable
#print axioms derive
end
end SigmaLocalization
