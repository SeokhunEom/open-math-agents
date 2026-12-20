import SigmaDuneLocal

/-! At primes of the modulus use the shifted row. Elsewhere retain the best original logarithmic derivative. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}
open SigmaSum

def credit [Fintype J] (M a q : ℕ) (g : J → ℚ) (p : Place ℚ → ℝ) (v : Place ℚ) :=
  p v-trim (ceiling q g) M v-arch v (log (a:ℝ)-log M)-log (v.abv (M*(q:ℚ)))

lemma pick [Fintype J] (m : 0< M) (s : 0< a) (t : 0< q) (d : 0< w)
    (b : ∀ j,g j≠0) (e : ∃ j,p v+fee (f j) v≤ log (v.abv (g j))) :
    ∃ j,credit M a q g p v≤ log (v.abv (jac (M:ℚ) a q w g j))-penalty v (row (a:ℚ) q w f j) := by
  have h : (M:ℚ)*q≠0 := by positivity
  have J₀ (j) : jac (M:ℚ) a q w g j≠0 := jac_nz (by positivity) (by positivity)
    (by positivity) (by positivity) b j
  suffices ∃ j,p v-trim (ceiling q g) M v-arch v (log (a:ℝ)-log M)≤
      log (v.abv (M*(q:ℚ)*jac (M:ℚ) a q w g j))-penalty v (row (a:ℚ) q w f j) by
    obtain ⟨j,r⟩ := this
    rw [map_mul,Real.log_mul (v.abv.pos h).ne' (v.abv.pos (J₀ _)).ne'] at r
    exact ⟨j,by unfold credit;linarith only [r]⟩
  by_cases c : hit M v
  · refine ⟨none,?_⟩
    have u : ¬v.IsInf := by
      cases v with
      | inf _ => exact False.elim c
      | fin _ => intro z;cases z
    rw [trim,ite_eq_left c,arch_eq_zero u,jac,row,
      show M*(q:ℚ)*(1/(M*(w:ℚ)*q))=1/w by field_simp]
    linarith only [ceiling_at q e,shift d c,pair_fee v (w:ℚ) q]
  obtain ⟨j,i⟩ := e
  refine ⟨some j,?_⟩
  rw [trim,ite_eq_right c,jac,row,show M*(q:ℚ)*(g j/(a*q))=M/(a:ℚ)*g j by field_simp,
    map_mul,Real.log_mul (v.abv.pos (by positivity)).ne' (v.abv.pos (b j)).ne']
  linarith only [i,seed m s c,pair_fee v (a:ℚ) (f j)]

#print axioms pick
end
end SigmaDune
