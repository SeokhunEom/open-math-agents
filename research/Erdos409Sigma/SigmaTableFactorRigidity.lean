import SigmaTableFactorSigned
import SigmaTableFactorDivisor

/-! A nonconstant square divisor with listed denominators recovers the prime up to constant scale. -/

namespace SigmaTableFactor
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

theorem rigidity (h : x∈ringAt l) (e : y∈ringAt l)
    (a₀ : ∀ᶠ i in u,(a i).Prime) (q₀ : ∀ᶠ i in u,(q i).Prime)
    (v : x*y^2 = variableAt u a*variableAt u q^2) (k : y ∉ constants l) :
    ∃ t ∈ constants l,t≠0 ∧ y=t*variableAt u q := by
  let m i := (y.rep i).num.natAbs
  let d i := (x.rep i).den*(y.rep i).den
  have z : listed u N d := SigmaTables.listed.mul h e
  have b : ∀ᶠ i in u,m i ∣ q i*d i := by
    have g := v
    rw [←mk_rep x,←mk_rep y] at g
    unfold variableAt at g
    rw [←map_pow,←map_mul,←map_pow,←map_mul] at g
    filter_upwards [mk_eq_mk.mp g,a₀] with i t p
    exact discard p (clear (q:=q i) t)
  let W := variableAt u (fun i => (y.rep i).den)
  have u₀ : W ∈ constants l := constant l e
  have r := signed u y
  have v' := factor l b z (Eventually.of_forall fun _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) q₀
  rcases v' with w|⟨t,g,f⟩
  · apply (k _).elim
    rcases r with r|r
    · exact r.symm ▸ div_mem w u₀
    exact r.symm ▸ neg_mem (div_mem w u₀)
  have go (s : U u) (m : s∈constants l) (g : y=s*variableAt u q) :
      ∃ t ∈ constants l,t≠0 ∧ y=t*variableAt u q :=
    ⟨s,m,fun h => k (by rw [g,h,zero_mul];exact zero_mem _),g⟩
  change y=variableAt u m/W ∨ y= -(variableAt u m/W) at r
  rw [f,mul_div_right_comm] at r
  rcases r with r|r
  · exact go _ (div_mem g u₀) r
  exact go _ (neg_mem (div_mem g u₀)) (by rw [neg_mul];exact r)

#print axioms rigidity
end
end SigmaTableFactor
