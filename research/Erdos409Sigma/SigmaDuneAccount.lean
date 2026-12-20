import SigmaDuneTransfer

/-! The sum of the guaranteed scores is bounded by the shared cost plus an arbitrarily small loss. -/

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
variable {s : ℕ → A → ℕ} {H : ℕ → ℝ} {δ : ℝ}
open SigmaDouble (lift liftprod)

theorem estimate [Finite J] {f : I → J → Fin 2 → U u} {g : I → J → U u}
    (p : ∀ᶠ n in u,∀ j,0< s n j) (nf : ∀ i t k,f i t k≠0) (ng : ∀ i t,g i t≠0)
    (h : ∀ᶠ n in u,∀ i,Scores (f i) (g i) n (δ*H n))
    (b : Budget u H (join (SigmaUltralog.Z u s) f) (volume (SigmaUltralog.Z u s) g))
    (e : 0<ε) :
    ∀ᶠ n in u,Fintype.card I * δ * H n - expense (s n) ≤ charge ℚ ℚ + ε*H n := by
  have a := eventually_all.mpr fun i => eventually_all.mpr fun t =>
    eventually_all.mpr fun k => away (nf i t k)
  have c := eventually_all.mpr fun i => eventually_all.mpr fun t => away (ng i t)
  have l := eventually_all.mpr fun t => volrep s g t
  have z : ∀ᶠ n in u,∀ j,(s n j:ℚ)=(SigmaUltralog.Z u s j).rep n :=
    eventually_all.mpr fun j => mk_eq_iff.mp rfl
  filter_upwards [p,a,c,h,l,z,b ε e] with n pos u₁ u₂ m v q y
  choose P R lb pm r using m
  have t := sum_le_sum (s:=univ) fun i _ => lb i
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc] at t
  refine (sub_le_sub t le_rfl).trans (total pos _ _ P R u₁ u₂ pm r ?_)
  intro sel
  have w := y sel
  have eq : ∀ t,(fun k => (join (SigmaUltralog.Z u s) f t k).rep n)=
      join (fun j => (s n j:ℚ)) (fun i j k => (f i j k).rep n) t := by
    intro t;funext k;cases k with
    | inl j => exact (q j).symm
    | inr k => rfl
  simp only [eq,←v] at w
  exact w

#print axioms estimate
end
end SigmaDune
