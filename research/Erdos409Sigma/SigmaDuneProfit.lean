import SigmaDuneBlocks

/-! A single profitable one-dimensional menu survives every affine shift using a suitably cheap modulus. -/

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
open SigmaDouble (Columns prod_price shared_price expense area by_pairs vars along)
open SigmaVolumeModel SigmaRelativeBudget
variable [Fintype A] [Fintype I]

def Offers (M a q : ℕ) (f g : J → ℚ) (B : ℝ) :=
  ∃ p : Place ℚ → ℝ,∃ C : ℝ,B≤ C ∧ HasMean p C ∧
    ∀ w : ℕ,0< w → ∀ v,∃ j,p v≤ log (v.abv (jac (M:ℚ) a q w g j))-penalty v (row (a:ℚ) q w f j)

lemma obtain_offer [Fintype J] (m : 0< M) (s : 0< a) (t : 0< q)
    (b : ∀ j,g j≠0) (z : HasMean p B)
    (e : ∀ v,∃ j,p v+fee (f j) v≤ log (v.abv (g j)))
    (u : C≤ B-cut (ceiling q g) M-(log (a:ℝ)-log M)) :
    Offers M a q f g C := by
  have k := ((z.sub (trim_mean (ceiling_mean t g).light M)).sub
    (hasMean_arch (log (a:ℝ)-log M))).sub (hasMean_log (M*(q:ℚ)))
  rw [sub_zero] at k
  exact ⟨credit M a q g p,_,u,k,fun _ h v => pick m s t h b (e v)⟩

#print axioms Offers
#print axioms obtain_offer
end
end SigmaDune
