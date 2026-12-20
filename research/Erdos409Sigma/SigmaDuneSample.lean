import SigmaDuneTransport

/-! Each sampled quotient is positive and satisfies the affine equation over the shared field. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)

open SigmaVolumeModel SigmaRelativeBudget SigmaVolumeTest
open SigmaDouble (lift Samples Sample index Choice column level shifted modulus offset slope
  Accounts source rationalDer carrier closureOf matches_pair Match)
open SigmaTables (Partial Surface constants input coords plain Broad)
open SigmaLookup (lookup)
open SigmaGenericPair (variableAt pair)
open SigmaCopies (pull pull_at)
open SigmaUltralog (Z)
variable {u v : Ultrafilter ℕ} {N a q w M : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {k K : ℕ} {t : ℕ → Sample}
variable {J I A : Type} {X Y : J → U u} {s : ℕ → A → ℕ} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {δ ε : ℝ}

lemma positive (e : Samples u v N a q T k K t) (p : ∀ᶠ i in u,0< a i)
    (g : I → Choice t) (i) : ∀ᶠ n in v,0< shifted g a q n i := by
  filter_upwards [(e.projects (g i)).eventually p] with n z
  have ap : 0< column g a n i := z
  apply Nat.pos_of_ne_zero
  intro w
  have f := e.equation g n i
  rw [w,mul_zero] at f
  omega

lemma line (p : Accounts e l s) (g : I → Choice t) :
    Shift (Z v s) (variableAt v (modulus ∘ t)) (variableAt v (offset ∘ t))
      (variableAt v (slope ∘ t)) (Z v (column g a)) (Z v (column g q))
      (Z v (shifted g a q)) := by
  refine ⟨p.mod,p.off,p.slope_mem,?_,?_⟩
  · apply mk_ne_zero.mpr
    exact .of_forall fun n => Nat.cast_ne_zero.mpr
      (Nat.zero_lt_of_lt ((e.uniform n).band 0).pos).ne'
  intro i
  simp only [variableAt,Z,SigmaUltralog.N,←map_mul,←map_add]
  apply mk_eq_mk.mpr
  filter_upwards with n
  simp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply]
  exact_mod_cast e.equation g n i

#print axioms positive
#print axioms line
end
end SigmaDune
