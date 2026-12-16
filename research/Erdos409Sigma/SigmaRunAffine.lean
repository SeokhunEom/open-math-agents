import SigmaRunPosition

/-! Affine relations with coefficients of subpower size descend to the scalar field. Proportional large primes are equal. -/

namespace SigmaLong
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
open SigmaDense (level)
open SigmaShift (Free Equivalent Similar Proportional base)
open SigmaLabels (select)
open SigmaEnvelope (Cap)
variable {u : Ultrafilter ℕ} {N B x y q a r b z c : ℕ → ℕ}
variable {i j k d m n : ℕ}

def Fit (B x y : ℕ) : Prop :=
  ∃ c d e : ℤ,c≠0 ∧ d≠0 ∧ c.natAbs ≤ B ∧ d.natAbs ≤ B ∧ e.natAbs ≤ B ∧ d*y=c*x+e

def integer (u : Ultrafilter ℕ) (a : ℕ → ℤ) := liftQ u (fun i => (a i:ℚ))

lemma scalar (l : Tendsto N u atTop) (p : Cap B) {a : ℕ → ℤ}
    (e : ∀ᶠ i in u,(a i).natAbs≤B (N i)) : integer u a ∈ Base l := by
  apply lift_little.mpr
  intro t h
  filter_upwards [e,l.eventually (p.moderate t⁻¹ (by positivity))] with i w g
  rw [height_log]
  apply le_trans _ (show log (B (N i))≤ t*rate N i from (inv_mul_le_iff₀ h).mp g.le)
  apply Real.log_le_log (by positivity)
  have y := p.pos (N i)
  simp only [Rat.num_intCast,Rat.den_intCast]
  exact_mod_cast max_le w (show 1≤B (N i) from y)

lemma integer_ne {a : ℕ → ℤ} (e : ∀ᶠ i in u,a i≠0) : integer u a ≠ 0 :=
  mk_ne_zero.mpr (e.mono fun _ g => by exact_mod_cast g)

theorem fit (l : Tendsto N u atTop) (p : Cap B)
    (h : ∀ᶠ i in u,Fit (B (N i)) (x i) (y i)) :
    Equivalent (Base l) (variableAt u x) (variableAt u y) := by
  unfold Fit at h
  obtain ⟨c,g⟩ := select h
  obtain ⟨d,w⟩ := select g
  obtain ⟨e,v⟩ := select w
  have nc := integer_ne (v.mono fun _ s => s.1)
  have nd := integer_ne (v.mono fun _ s => s.2.1)
  have f : integer u d * variableAt u y = integer u c * variableAt u x + integer u e := by
    unfold integer variableAt
    rw [←map_mul,←map_mul,←map_add]
    apply mk_eq_mk.mpr
    filter_upwards [v] with i t
    simp only [Pi.mul_apply,Pi.add_apply]
    exact_mod_cast t.2.2.2.2.2
  have z := scalar l p (v.mono fun _ t => t.2.2.2.1)
  refine ⟨⟨_,div_mem (scalar l p (v.mono fun _ t => t.2.2.1)) z⟩,
    ⟨_,div_mem (scalar l p (v.mono fun _ t => t.2.2.2.2.1)) z⟩,?_,?_⟩
  · exact fun t => div_ne_zero nc nd (congrArg Subtype.val t)
  change variableAt u y=integer u c/integer u d * variableAt u x+integer u e/integer u d
  field_simp
  linear_combination f

theorem different (l : Tendsto N u atTop)
    (e : ∀ᶠ i in u,N i≤x i ∧ (x i).Prime ∧ (y i).Prime ∧ x i≠y i) :
    ¬ Proportional (Base l) (variableAt u x) (variableAt u y) := by
  rintro ⟨c,_,p⟩
  obtain ⟨v,w,hv,hw,f⟩ := SigmaPrimeResidue.coprime l
    (e.mono fun _ h => (Nat.coprime_primes h.2.1 h.2.2.1).mpr h.2.2.2)
  have t := large l (e.mono fun _ h => h.1)
  apply t.2
  have z : (variableAt u x)⁻¹=v+(c:U u)*w := by
    rw [p] at f
    apply mul_left_cancel₀ t.1
    change variableAt u x * (variableAt u x)⁻¹=variableAt u x * _
    rw [mul_inv_cancel₀ (show variableAt u x≠0 from t.1)]
    change variableAt u x*v+(c:U u)*variableAt u x*w=1 at f
    linear_combination -f
  change (variableAt u x)⁻¹∈regular l
  rw [z]
  exact add_mem hv (mul_mem ((regular l).algebraMap_mem c) hw)

#print axioms scalar
#print axioms integer_ne
#print axioms fit
#print axioms different
end
end SigmaLong
