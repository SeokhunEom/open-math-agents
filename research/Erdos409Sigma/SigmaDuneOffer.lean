import SigmaDuneProfit

/-! A profitable family works for every modulus in one band. -/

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
open SigmaVolumeTest

theorem offer [Fintype J] (l : Tendsto N u atTop)
    (pa : ∀ᶠ i in u,0< T i) (ma : SigmaOrbit.boundedHeight l (rate N) (variableAt u T))
    (y : ∀ᶠ i in u,0< Q i) (a : variableAt u Q∈small (rate_top l))
    (t : ∀ j,Z j∈small (rate_top l)) (ng : ∀ j,Z j≠0)
    (e : 0<ε) (m : ∀ᶠ i in u,∃ r,ε*rate N i≤ r ∧ Admits Y Z i r) :
    ∃ δ : ℝ,0<δ ∧ ∃ k K,Rule k K ∧
      ∀ᶠ i in u,∀ M,Band (N i) k K M →
        Offers M (T i) (Q i) (fun j => (Y j).rep i) (fun j => (Z j).rep i) (δ*rate N i) := by
  have p : 0<ε/4 := by positivity
  obtain ⟨k,K,r,h,b⟩ := (limited l y a t).find l p
  refine ⟨_,p,k,K,r,?_⟩
  filter_upwards [b,SigmaDouble.nat_bound ma p pa,pa,y,m,
    eventually_all.mpr (fun j => away (ng j)),(rate_top l).eventually (eventually_ge_atTop 0)]
    with i x v s w g z o
  intro M d
  obtain ⟨R,q,P,L,H⟩ := g
  refine obtain_offer (Nat.zero_lt_of_lt d.pos) s w z L H ?_
  have c := x M d
  have f := d.close h
  unfold env at c
  unfold rate at *
  linarith only [q,v,c,f,mul_nonneg e.le o]

#print axioms offer
end
end SigmaDune
