import SigmaDuneCombine

/-! A bound on all choices at all places bounds the sum of local credits. -/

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

theorem total [Finite J] {s : A → ℕ} (hs : ∀ j,0< s j)
    (f : I → J → Fin 2 → ℚ) (g : I → J → ℚ)
    (p : I → Place ℚ → ℝ) (r : I → ℝ)
    (nf : ∀ i t j,f i t j≠0) (ng : ∀ i t,g i t ≠ 0)
    (m : ∀ i,HasMean (p i) (r i))
    (h : ∀ i v,∃ t,p i v ≤ log (v.abv (g i t)) - penalty v (f i t))
    {L : ℝ} (b : ∀ sel : Place ℚ → I → J,∑ᶠ v : Place ℚ,v.weight *
      (log (v.abv (volume (fun j => (s j:ℚ)) g (sel v))) -
        penalty v (join (fun j => (s j:ℚ)) f (sel v))) ≤ L) :
    (∑ i,r i) - expense s ≤ L := by
  choose sel e using combine hs f g p ng h
  have n (t : I → J) (j) : join (fun j => (s j:ℚ)) f t j≠0 := by
    rcases j with j|⟨i,j⟩
    · exact Nat.cast_ne_zero.mpr (hs j).ne'
    exact nf i _ j
  have right : HasMean (fun v : Place ℚ =>
      log (v.abv (volume (fun j => (s j:ℚ)) g (sel v))) -
        penalty v (join (fun j => (s j:ℚ)) f (sel v)))
      (∑ᶠ v : Place ℚ,v.weight *
      (log (v.abv (volume (fun j => (s j:ℚ)) g (sel v))) -
        penalty v (join (fun j => (s j:ℚ)) f (sel v)))) :=
    ⟨(finiteSupport_log _ sel).sub (finiteSupport_penalty n sel),rfl⟩
  exact (((hasMean_sum (s:=univ) (f:=p) (m:=r) (fun i _ => m i)).sub
    (hasMean_arch (expense s))).le right e).trans (b sel)

#print axioms total
end
end SigmaDune
